package cliffordmachine;

import dev.supirvast.vastir.pass.Pass;
import dev.supirvast.vastir.tools.Accelerator;
import dev.supirvast.vastir.tools.PassRunner;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;

/**
 * A stabilizer tableau on the GPU, or by the same kernels on the CPU: {@code runW} in CliffordMachine/Packed.lean.
 * It starts at {@code |0…0⟩} and keeps its state from one {@link #run} to the next.
 *
 * <p>Owned by one thread.
 */
public final class CliffordMachine implements AutoCloseable {

    /** Gates and segments uploaded at once, and the steps recorded in one submission. */
    private static final int GATES = 1 << 16, SEGMENTS = 1 << 12, STEPS = 64;
    /** The longest run of gates in one dispatch, so that none holds the device for long. */
    private static final int LONGEST = 4096;
    private static final int WORKGROUP = 64;

    /** What a run measured, in order, and which outcomes were a coin rather than determined by the state. */
    public record Outcomes(BitSet bits, BitSet random, int count) {}

    /** The buffers of {@code Packed}: {@code x} and {@code z} by qubit and then by word, and the signs. */
    public record Tableau(int qubits, int words, int[] x, int[] z, int[] r) {
        public boolean x(int row, int qubit) { return bit(x[qubit * words + (row >> 5)], row); }
        public boolean z(int row, int qubit) { return bit(z[qubit * words + (row >> 5)], row); }
        public boolean r(int row) { return bit(r[row >> 5], row); }
        private static boolean bit(int word, int k) { return (word >>> (k & 31) & 1) != 0; }
    }

    private final Kernels kernels;
    private final PassRunner runner;
    private final List<Pass> steps;

    private CliffordMachine(Kernels kernels, PassRunner runner) {
        this.kernels = kernels;
        this.runner = runner;
        List<Pass> all = new ArrayList<>();
        for (int k = 0; k < STEPS; k++) {
            all.addAll(kernels.step);
        }
        steps = List.copyOf(all);
        runner.prepare(kernels.step);
        runner.write("mask", kernels.stabMask());
        reset();
    }

    /** On {@code accelerator}, which the machine uses and does not close. */
    public static CliffordMachine gpu(Accelerator accelerator, int qubits) {
        if (!accelerator.capabilities().gpuAvailable()) {
            throw new IllegalStateException("no Vulkan device");
        }
        Kernels kernels = new Kernels(qubits, GATES, SEGMENTS);
        return new CliffordMachine(kernels, PassRunner.gpu(accelerator, kernels, WORKGROUP, PassRunner.NO_SUBGROUP));
    }

    /** The same kernels, run by supirvast's CPU backend. */
    public static CliffordMachine cpu(int qubits) {
        Kernels kernels = new Kernels(qubits, GATES, SEGMENTS);
        return new CliffordMachine(kernels, PassRunner.cpu(kernels, WORKGROUP, PassRunner.NO_SUBGROUP));
    }

    /** Whether the state lives on a GPU. */
    public boolean onDevice() {
        return runner.onDevice();
    }

    /** Back to {@code |0…0⟩}: {@code init}. */
    public void reset() {
        int n = kernels.n, m = kernels.m;
        int[] x = new int[n * m], z = new int[n * m];
        for (int j = 0; j < n; j++) {
            x[j * m + (j >> 5)] = 1 << (j & 31);
            z[j * m + ((n + j) >> 5)] = 1 << ((n + j) & 31);
        }
        runner.write("x", x);
        runner.write("z", z);
        runner.write("r", new int[m]);
    }

    /**
     * Runs {@code circuit}. Measurement {@code k} takes {@code coins.get(k)} as its outcome if the state leaves it
     * open, and ignores it otherwise.
     */
    public Outcomes run(Circuit circuit, BitSet coins) {
        if (circuit.qubits != kernels.n) {
            throw new IllegalArgumentException("a circuit on " + circuit.qubits + " qubits, a machine of " + kernels.n);
        }
        BitSet bits = new BitSet(), random = new BitSet();
        int[] ops = new int[3 * GATES], seg = new int[2 * SEGMENTS];
        int k = 0, done = 0;
        while (k < circuit.size()) {
            int gates = 0, segments = 0, measured = 0, open = 0;   // open: gates not yet in a segment
            while (k < circuit.size() && gates < GATES && segments < SEGMENTS) {
                boolean measure = circuit.code(k) == Circuit.MEASURE;
                if (!measure) {
                    ops[3 * gates] = circuit.code(k);
                    ops[3 * gates + 1] = circuit.a(k);
                    ops[3 * gates + 2] = circuit.b(k);
                    gates++;
                    open++;
                }
                if (measure || open == LONGEST || gates == GATES || k + 1 == circuit.size()) {
                    seg[2 * segments] = gates;
                    seg[2 * segments + 1] = measure ? circuit.a(k) : -1;
                    segments++;
                    open = 0;
                    measured += measure ? 1 : 0;
                }
                k++;
            }
            submit(ops, gates, seg, segments, coins, done, measured);
            if (measured > 0) {
                int[] out = runner.read("out"), coin = runner.read("random");
                for (int q = 0; q < measured; q++) {
                    bits.set(done + q, out[q] != 0);
                    random.set(done + q, coin[q] != 0);
                }
            }
            done += measured;
        }
        return new Outcomes(bits, random, done);
    }

    private void submit(int[] ops, int gates, int[] seg, int segments, BitSet coins, int done, int measured) {
        if (gates > 0) {
            runner.write("ops", Arrays.copyOf(ops, 3 * gates));
        }
        runner.write("seg", Arrays.copyOf(seg, 2 * segments));
        if (measured > 0) {
            int[] c = new int[measured];
            for (int q = 0; q < measured; q++) {
                c[q] = coins.get(done + q) ? 1 : 0;
            }
            runner.write("coins", c);
        }
        int[] ctl = new int[Kernels.CTL];
        ctl[Kernels.PIVOT] = Kernels.NONE;
        ctl[Kernels.SEGMENTS] = segments;
        runner.write("ctl", ctl);
        for (int s = 0; s < segments; s += STEPS) {
            runner.run(steps);
        }
    }

    /** Waits for everything run so far. */
    public void finish() {
        runner.finish();
    }

    public Tableau tableau() {
        return new Tableau(kernels.n, kernels.m, runner.read("x"), runner.read("z"), runner.read("r"));
    }

    @Override
    public void close() {
        runner.close();
    }
}
