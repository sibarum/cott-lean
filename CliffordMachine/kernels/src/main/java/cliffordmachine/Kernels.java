package cliffordmachine;

import dev.supirvast.vastir.build.Body;
import dev.supirvast.vastir.core.AtomicOp;
import dev.supirvast.vastir.core.BinaryOp;
import dev.supirvast.vastir.core.Buffer;
import dev.supirvast.vastir.core.Expr;
import dev.supirvast.vastir.core.Function;
import dev.supirvast.vastir.core.LocalVar;
import dev.supirvast.vastir.core.UnaryOp;
import dev.supirvast.vastir.pass.BufferSpec;
import dev.supirvast.vastir.pass.Buffered;
import dev.supirvast.vastir.pass.Pass;
import dev.supirvast.vastir.type.Type;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import static dev.supirvast.vastir.build.Body.I32;
import static dev.supirvast.vastir.build.Body.add;
import static dev.supirvast.vastir.build.Body.bitCount;
import static dev.supirvast.vastir.build.Body.eq;
import static dev.supirvast.vastir.build.Body.i;
import static dev.supirvast.vastir.build.Body.load;
import static dev.supirvast.vastir.build.Body.lowestBit;
import static dev.supirvast.vastir.build.Body.lt;
import static dev.supirvast.vastir.build.Body.mul;
import static dev.supirvast.vastir.build.Body.neg;
import static dev.supirvast.vastir.build.Body.sub;
import static dev.supirvast.vastir.build.Body.v;

/**
 * The tableau's kernels, for a fixed number of qubits. The specification is CliffordMachine/Packed.lean, and the names
 * in the comments are its.
 *
 * <h2>Layout</h2>
 *
 * Columns, as {@code Packed}: for qubit {@code j}, words {@code j·m … j·m + m − 1} of {@code x} and of {@code z}, one
 * bit per row, with row {@code k} at bit {@code k % 32} of word {@code k / 32}. Destabilizer {@code i} is row
 * {@code i}, stabilizer {@code i} is row {@code n + i}.
 *
 * <h2>Steps</h2>
 *
 * A circuit is cut into segments: a run of gates, then at most one measurement. One step does one segment, in five
 * passes, and which segment is read from {@code ctl}, so the same recorded passes run any circuit and the choice
 * between the two kinds of measurement is made on the device.
 *
 * <ol>
 *   <li>{@code gates}, one invocation per word of rows. A gate's output word depends on the input words of the same
 *       number alone ({@code row_act}), so an invocation runs the whole run of gates with nothing to wait for.</li>
 *   <li>{@code pivot}, per word: the first stabilizer with an {@code x} bit at the measured qubit ({@code pivotW}).</li>
 *   <li>{@code qubits}, per qubit. With a pivot, copies the pivot row's bits out, each spread to a word. Without one,
 *       adds this qubit's part of the deterministic outcome to a shared counter.</li>
 *   <li>{@code random}, per word: {@code randomW}, if there is a pivot.</li>
 *   <li>{@code advance}, once: writes the outcome and moves to the next segment.</li>
 * </ol>
 */
final class Kernels implements Buffered {

    /** {@code ctl}: the segment, the pivot's row or {@link #NONE}, the phase counter, the measurement, the segments. */
    static final int SEGMENT = 0, PIVOT = 1, TOTAL = 2, MEASURED = 3, SEGMENTS = 4, CTL = 5;
    static final int NONE = Integer.MAX_VALUE;

    private static final Buffer XS = new Buffer("x", 0, I32), ZS = new Buffer("z", 1, I32), RS = new Buffer("r", 2, I32),
            CTLB = new Buffer("ctl", 3, I32), SEG = new Buffer("seg", 4, I32);
    private static final Buffer OPS = new Buffer("ops", 5, I32);
    private static final Buffer MASK = new Buffer("mask", 5, I32);
    private static final Buffer ROW = new Buffer("row", 5, I32), COINS = new Buffer("coins", 6, I32);
    private static final Buffer QMASK = new Buffer("mask", 6, I32);
    private static final Buffer OUT = new Buffer("out", 5, I32), RANDOM = new Buffer("random", 6, I32);

    final int n;
    final int m;
    final List<Pass> step;
    private final Map<String, BufferSpec> buffers = new LinkedHashMap<>();

    /** @param gates the gates one upload can hold, {@code segments} the segments, and so the measurements */
    Kernels(int n, int gates, int segments) {
        this.n = n;
        this.m = (2 * n + 31) / 32;
        buffer("x", n * m);
        buffer("z", n * m);
        buffer("r", m);
        buffer("ctl", CTL);
        buffer("seg", 2 * segments);
        buffer("ops", 3 * gates);
        buffer("mask", m);
        buffer("row", 2 * n + 1);
        buffer("coins", segments);
        buffer("out", segments);
        buffer("random", segments);
        step = List.of(
                pass("gates", m, this::gates, XS, ZS, RS, CTLB, SEG, OPS),
                pass("pivot", m, this::pivot, XS, ZS, RS, CTLB, SEG, MASK),
                pass("qubits", n, this::qubits, XS, ZS, RS, CTLB, SEG, ROW, QMASK),
                pass("random", m, this::random, XS, ZS, RS, CTLB, SEG, ROW, COINS),
                pass("advance", 1, this::advance, XS, ZS, RS, CTLB, SEG, OUT, RANDOM));
    }

    /** {@code stabMask}: the bits of each word that are stabilizers. */
    int[] stabMask() {
        int[] mask = new int[m];
        for (int k = n; k < 2 * n; k++) {
            mask[k >> 5] |= 1 << (k & 31);
        }
        return mask;
    }

    @Override
    public Map<String, BufferSpec> buffers() {
        return buffers;
    }

    private void buffer(String name, int length) {
        buffers.put(name, new BufferSpec(name, I32, length));
    }

    // --- the kernels -------------------------------------------------------------------------------------

    /** {@code Packed.act}, for every gate of the segment in order. */
    private void gates(Body b, Expr w) {
        LocalVar s = b.let("s", ctl(SEGMENT));
        LocalVar g = b.let("g", i(0));
        b.when(lt(i(0), v(s)), t -> t.set(g, load(SEG, mul(i(2), sub(v(s), i(1))))));
        LocalVar end = b.let("end", load(SEG, mul(i(2), v(s))));
        LocalVar r = b.let("r", load(RS, w));
        b.loop(lt(v(g), v(end)), l -> {
            LocalVar op = l.let("op", load(OPS, mul(i(3), v(g))));
            LocalVar a = l.let("a", at(load(OPS, add(mul(i(3), v(g)), i(1))), w));
            LocalVar xa = l.let("xa", load(XS, v(a)));
            LocalVar za = l.let("za", load(ZS, v(a)));
            l.when(eq(v(op), i(Circuit.H)), t -> {
                t.set(r, xor(v(r), and(v(xa), v(za))));
                t.store(XS, v(a), v(za));
                t.store(ZS, v(a), v(xa));
            });
            l.when(eq(v(op), i(Circuit.S)), t -> {
                t.set(r, xor(v(r), and(v(xa), v(za))));
                t.store(ZS, v(a), xor(v(za), v(xa)));
            });
            l.when(eq(v(op), i(Circuit.X)), t -> t.set(r, xor(v(r), v(za))));
            l.when(eq(v(op), i(Circuit.Y)), t -> t.set(r, xor(v(r), xor(v(xa), v(za)))));
            l.when(eq(v(op), i(Circuit.Z)), t -> t.set(r, xor(v(r), v(xa))));
            l.when(lt(i(Circuit.Z), v(op)), two -> {
                LocalVar c = two.let("b", at(load(OPS, add(mul(i(3), v(g)), i(2))), w));
                LocalVar xb = two.let("xb", load(XS, v(c)));
                LocalVar zb = two.let("zb", load(ZS, v(c)));
                two.when(eq(v(op), i(Circuit.CZ)), t -> {
                    t.set(r, xor(v(r), and(and(v(xa), v(xb)), xor(v(za), v(zb)))));
                    t.store(ZS, v(a), xor(v(za), v(xb)));
                    t.store(ZS, v(c), xor(v(zb), v(xa)));
                });
                two.when(eq(v(op), i(Circuit.CNOT)), t -> {
                    t.set(r, xor(v(r), and(and(v(xa), v(zb)), not(xor(v(xb), v(za))))));
                    t.store(XS, v(c), xor(v(xb), v(xa)));
                    t.store(ZS, v(a), xor(v(za), v(zb)));
                });
            });
            l.set(g, add(v(g), i(1)));
        });
        b.store(RS, w, v(r));
    }

    /** {@code pivotW}: the least row over the words, by an atomic minimum. */
    private void pivot(Body b, Expr w) {
        LocalVar a = b.let("a", measured());
        b.when(lt(i(-1), v(a)), t -> {
            LocalVar c = t.let("c", and(load(XS, at(v(a), w)), load(MASK, w)));
            t.when(Body.not(eq(v(c), i(0))), u ->
                    u.atomic(AtomicOp.MIN, CTLB, i(PIVOT), add(mul(i(32), w), lowestBit(v(c)))));
        });
    }

    private void qubits(Body b, Expr j) {
        LocalVar a = b.let("a", measured());
        LocalVar p = b.let("p", ctl(PIVOT));
        b.when(lt(i(-1), v(a)), t -> {
            t.when(lt(v(p), i(NONE)), u -> copyPivot(u, j, v(p)));
            t.when(eq(v(p), i(NONE)), u -> deterministic(u, j, v(a)));
        });
    }

    /** The pivot row's bits at qubit {@code j}, and its sign, each {@code spread} to a word. */
    private void copyPivot(Body b, Expr j, Expr p) {
        LocalVar w = b.let("w", shr(p, i(5)));
        b.store(ROW, j, spread(bit(load(XS, at(j, v(w))), p)));
        b.store(ROW, add(i(n), j), spread(bit(load(ZS, at(j, v(w))), p)));
        b.when(eq(j, i(0)), t -> t.store(ROW, i(2 * n), spread(bit(load(RS, v(w)), p))));
    }

    /**
     * One qubit's part of the total of the scratch row, on the columns. The rows multiplied are the stabilizers whose
     * destabilizer has an {@code x} bit at {@code a}; {@code sel} marks them. Before each, the scratch row's bits at
     * this qubit are the parities of the bits of the rows already in it, so a running parity down the column gives
     * every {@code g} of the reduction at once, and no row is copied out.
     */
    private void deterministic(Body b, Expr j, Expr a) {
        int shift = n & 31;
        LocalVar cx = b.let("cx", i(0));
        LocalVar cz = b.let("cz", i(0));
        LocalVar total = b.let("total", i(0));
        LocalVar w = b.let("w", i(n >> 5));
        LocalVar below = b.let("below", i(0));
        b.loop(lt(v(w), i(m)), l -> {
            // the destabilizers' column, moved up by n rows onto their stabilizers
            LocalVar d = l.let("d", load(XS, at(a, sub(v(w), i(n >> 5)))));
            LocalVar sel = l.let("sel", and(or(shl(v(d), i(shift)),
                    and(shr(v(below), i(32 - shift)), i((1 << shift) - 1))), load(QMASK, v(w))));
            l.set(below, v(d));
            LocalVar x = l.let("x", and(load(XS, at(j, v(w))), v(sel)));
            LocalVar z = l.let("z", and(load(ZS, at(j, v(w))), v(sel)));
            LocalVar px = l.let("px", xor(parities(l, v(x)), v(cx)));
            LocalVar pz = l.let("pz", xor(parities(l, v(z)), v(cz)));
            l.set(cx, spread(bit(v(px), i(31))));
            l.set(cz, spread(bit(v(pz), i(31))));
            // the parities before each row: take the row's own bit back out
            LocalVar vx = l.let("vx", xor(v(px), v(x)));
            LocalVar vz = l.let("vz", xor(v(pz), v(z)));
            l.set(total, add(v(total), sub(bitCount(plus(v(x), v(z), v(vx), v(vz))),
                    bitCount(minus(v(x), v(z), v(vx), v(vz))))));
            l.when(eq(j, i(0)), t ->
                    t.set(total, add(v(total), mul(i(2), bitCount(and(load(RS, v(w)), v(sel)))))));
            l.set(w, add(v(w), i(1)));
        });
        b.atomic(AtomicOp.ADD, CTLB, i(TOTAL), v(total));
    }

    /** {@code randomW}: every {@code rowsum} at once, then the pivot row moved, then {@code ±Z_a} written. */
    private void random(Body b, Expr w) {
        LocalVar a = b.let("a", measured());
        LocalVar p = b.let("p", ctl(PIVOT));
        b.when(Body.and(lt(i(-1), v(a)), lt(v(p), i(NONE))), t -> {
            LocalVar pBit = t.let("pBit", only(v(p), w));
            LocalVar dBit = t.let("dBit", only(sub(v(p), i(n)), w));
            LocalVar sel = t.let("sel", and(load(XS, at(v(a), w)), not(v(pBit))));
            LocalVar lo = t.let("lo", i(0));
            LocalVar hi = t.let("hi", i(0));
            LocalVar j = t.let("j", i(0));
            t.loop(lt(v(j), i(n)), l -> {
                LocalVar ux = l.let("ux", load(ROW, v(j)));
                LocalVar uz = l.let("uz", load(ROW, add(i(n), v(j))));
                LocalVar k = l.let("k", at(v(j), w));
                LocalVar x = l.let("x", load(XS, v(k)));
                LocalVar z = l.let("z", load(ZS, v(k)));
                LocalVar plus = l.let("plus", plus(v(ux), v(uz), v(x), v(z)));
                LocalVar minus = l.let("minus", minus(v(ux), v(uz), v(x), v(z)));
                l.set(hi, xor(v(hi), xor(and(v(lo), v(plus)), and(not(v(lo)), v(minus)))));
                l.set(lo, xor(v(lo), xor(v(plus), v(minus))));
                l.store(XS, v(k), and(put(xor(v(x), and(v(ux), v(sel))), v(dBit), v(ux)), not(v(pBit))));
                l.store(ZS, v(k), and(put(xor(v(z), and(v(uz), v(sel))), v(dBit), v(uz)), not(v(pBit))));
                l.set(j, add(v(j), i(1)));
            });
            LocalVar za = t.let("za", at(v(a), w));
            t.store(ZS, v(za), or(load(ZS, v(za)), v(pBit)));
            LocalVar ur = t.let("ur", load(ROW, i(2 * n)));
            t.store(RS, w, put(put(xor(load(RS, w), and(xor(v(ur), v(hi)), v(sel))), v(dBit), v(ur)), v(pBit),
                    spread(load(COINS, ctl(MEASURED)))));
        });
    }

    private void advance(Body b, Expr unused) {
        LocalVar a = b.let("a", measured());
        LocalVar p = b.let("p", ctl(PIVOT));
        LocalVar k = b.let("k", ctl(MEASURED));
        b.when(lt(i(-1), v(a)), t -> {
            // the random outcome is the coin, which the pivot row's sign now holds
            t.when(lt(v(p), i(NONE)), u -> {
                u.store(OUT, v(k), bit(load(RS, shr(v(p), i(5))), v(p)));
                u.store(RANDOM, v(k), i(1));
            });
            t.when(eq(v(p), i(NONE)), u -> {
                u.store(OUT, v(k), bit(ctl(TOTAL), i(1)));
                u.store(RANDOM, v(k), i(0));
            });
            t.store(CTLB, i(MEASURED), add(v(k), i(1)));
        });
        b.store(CTLB, i(PIVOT), i(NONE));
        b.store(CTLB, i(TOTAL), i(0));
        b.store(CTLB, i(SEGMENT), add(ctl(SEGMENT), i(1)));
    }

    // --- words -------------------------------------------------------------------------------------------

    /** {@code plusW}: where {@code g = +1}. */
    private static Expr plus(Expr ux, Expr uz, Expr vx, Expr vz) {
        return or(or(and(and(ux, uz), and(not(vx), vz)), and(and(ux, not(uz)), and(vx, vz))),
                and(and(not(ux), uz), and(vx, not(vz))));
    }

    /** {@code minusW}: where {@code g = −1}. */
    private static Expr minus(Expr ux, Expr uz, Expr vx, Expr vz) {
        return or(or(and(and(ux, uz), and(vx, not(vz))), and(and(ux, not(uz)), and(not(vx), vz))),
                and(and(not(ux), uz), and(vx, vz)));
    }

    /** Bit {@code k} of the result is the parity of bits {@code 0 … k}. */
    private static Expr parities(Body b, Expr value) {
        LocalVar p = b.let("p", value);
        for (int s = 1; s < 32; s *= 2) {
            b.set(p, xor(v(p), shl(v(p), i(s))));
        }
        return v(p);
    }

    /** {@code only}: bit {@code k} of a column, in the word that holds it, and 0 in every other. */
    private static Expr only(Expr k, Expr w) {
        return new Expr.Select(eq(shr(k, i(5)), w), shl(i(1), and(k, i(31))), i(0));
    }

    /** {@code put}, with the new value spread to a word. */
    private static Expr put(Expr c, Expr place, Expr value) {
        return or(and(c, not(place)), and(value, place));
    }

    private static Expr bit(Expr word, Expr k) {
        return and(shr(word, and(k, i(31))), i(1));
    }

    /** {@code spread}: {@code 0 − b}. */
    private static Expr spread(Expr b) {
        return neg(b);
    }

    private Expr at(Expr qubit, Expr w) {
        return add(mul(qubit, i(m)), w);
    }

    private static Expr ctl(int k) {
        return load(CTLB, i(k));
    }

    /** The qubit this segment measures, or −1. */
    private static Expr measured() {
        return load(SEG, add(mul(i(2), ctl(SEGMENT)), i(1)));
    }

    private static Expr and(Expr a, Expr b) {
        return new Expr.Binary(BinaryOp.BIT_AND, a, b);
    }

    private static Expr or(Expr a, Expr b) {
        return new Expr.Binary(BinaryOp.BIT_OR, a, b);
    }

    private static Expr xor(Expr a, Expr b) {
        return new Expr.Binary(BinaryOp.BIT_XOR, a, b);
    }

    private static Expr not(Expr a) {
        return new Expr.Unary(UnaryOp.NOT, a);
    }

    private static Expr shl(Expr a, Expr s) {
        return new Expr.Binary(BinaryOp.SHIFT_LEFT, a, s);
    }

    /** Arithmetic, on signed words: every use masks what the sign fills in. */
    private static Expr shr(Expr a, Expr s) {
        return new Expr.Binary(BinaryOp.SHIFT_RIGHT, a, s);
    }

    private interface Writer {
        void write(Body b, Expr id);
    }

    /** A pass of {@code count} invocations that does nothing once every segment is done. */
    private static Pass pass(String name, int count, Writer writer, Buffer... bindings) {
        Body b = new Body();
        LocalVar id = b.let("id", new Expr.InvocationId());
        b.when(Body.and(lt(v(id), new Expr.InvocationCount()), lt(ctl(SEGMENT), ctl(SEGMENTS))),
                t -> writer.write(t, v(id)));
        List<String> names = new ArrayList<>();
        for (Buffer buffer : bindings) {
            names.add(buffer.name());
        }
        Function kernel = new Function(name, new Type.FunctionType(Type.VOID, List.of()), b.finish());
        return new Pass(name, kernel, List.of(bindings), names, count);
    }
}
