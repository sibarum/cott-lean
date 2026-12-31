import java.util.*;
import java.util.stream.IntStream;

/**
 * ThreeEnds again, with the fault of its first run taken out. Run: java -Xmx2g ThreeLines.java > three-lines-results.txt        (checks only: java ThreeLines.java check)
 *
 * The fault: two ends on a diagonal were joined by an L-shaped path. That is far from the true state of the line, and their energy came out too high: at b = 5.8, 4.24 steps apart,
 * 1.049, where the straight distances 4 and 5 (0.995 and 1.117) put it near 1.025. The excess of three ends takes away 1.5 times that, so it came out too low.
 *
 * What is changed, after seeing the first run:
 *  - Ends are joined by the average of all shortest paths, for two ends and for three. For three the lines start at the grid point nearest the middle.
 *  - Each link in time is replaced by its average with all other links held (12 tries). This changes no mean and lowers the noise. It needs ends that are not next to each other.
 *  - Only triangles with equal sides, a sqrt(2) long, a = 1 to 4, in 4 orientations. Two ends on the same diagonals, and on straight lines 2 to 5 long as a check:
 *    the energy of two ends must be one curve in the distance.
 *
 * Excess = V3 - 1.5 V2. Separate pulls: 0. Lines that meet: K (Y - P/2) = K a (sqrt(6) - 1.5 sqrt(2)) when far apart, with K from TripleForce. Share = excess over that.
 *
 * Expected, written before this program's first run, from memory of published fits (Takahashi, Suganuma and others): V3 = -0.123 x 3/side + 0.103 Y + 0.909 and
 * V2 = -0.261/r + 0.108 r + 0.612 at b = 5.8. For a = 3 they give V3 = 1.58, V2 = 1.01, and a share near 0.6. So: a share that grows with a and passes one half.
 * Against lines that meet: a share that stays near 0 at a = 3 and 4 with an error below 0.2.
 */
public class ThreeLines {
    static final int M = 18, FAR = 4, LONG = 5, CHAINS = 5, BINS = 4, EACH = 6, TRIES = 12;
    static final double[] B = {5.7, 5.8, 5.9}, ROOT = {0.402, 0.333, 0.274};     // sqrt(K) from triple-results.txt
    static final int[] SMOOTH = {10, 15, 20};

    /** The average of all shortest paths by the step (x, y, z), from every node. Built one time at a time, to keep memory small. */
    static double[] path(TripleForce g, double[] v, int[] step) {
        int time = g.size[3], space = g.sites / time; double[] o = new double[M * g.sites];
        for (int n = 0; n < time; n++) System.arraycopy(path(g, v, step, n * space, space, new HashMap<>()), 0, o, M * n * space, M * space);
        return o;
    }
    static double[] path(TripleForce g, double[] v, int[] step, int first, int space, Map<List<Integer>, double[]> known) {
        List<Integer> name = List.of(step[0], step[1], step[2]); double[] o = known.get(name);
        if (o != null) return o;
        o = new double[M * space]; int all = 0; double[] t = new double[M];
        for (int c : step) all += Math.abs(c);
        if (all == 0) for (int s = 0; s < space; s++) for (int i = 0; i < 3; i++) o[M * s + 8 * i] = 1;
        for (int d = 0; d < 3; d++) if (step[d] != 0) {
            int[] less = step.clone(); less[d] -= Integer.signum(step[d]);
            double[] before = path(g, v, less, first, space, known); double share = (double) Math.abs(step[d]) / all;
            for (int s = 0; s < space; s++) {
                int x = go(g, first + s, less);
                System.arraycopy(before, M * s, t, 0, M);
                if (step[d] > 0) TripleForce.mul(t, v, TripleForce.at(x, d), false); else TripleForce.mul(t, v, TripleForce.at(g.down[d][x], d), true);
                for (int i = 0; i < M; i++) o[M * s + i] += share * t[i];
            }
        }
        known.put(name, o); return o;
    }
    static int go(TripleForce g, int s, int[] step) {
        for (int d = 0; d < 3; d++) for (int i = 0; i < Math.abs(step[d]); i++) s = (step[d] > 0 ? g.up : g.down)[d][s];
        return s;
    }
    /** Links in time, each averaged with all others held, put in a copy of v. */
    static double[] still(TripleForce g, double[] v) {
        double[] o = v.clone(), s = new double[M], t = new double[M], w = new double[M], q = new double[4], h = new double[4], now = new double[M];
        for (int x = 0; x < g.sites; x++) {
            int k = TripleForce.at(x, 3); g.around(g.u, x, 3, 4, s, t);
            System.arraycopy(g.u, k, now, 0, M); double[] sum = new double[M];
            for (int n = 0; n < TRIES; n++) { g.turn(now, 0, s, TripleForce.FRESH, w, q, h); for (int i = 0; i < M; i++) sum[i] += now[i] / TRIES; }
            System.arraycopy(sum, 0, o, k, M);
        }
        return o;
    }
    static final int[][] TURNS = {{1, 1, 1}, {-1, 1, 1}, {1, -1, 1}, {1, 1, -1}};
    /** [0][l][a]: three ends. [1][l][a]: two on a diagonal. [2][l][r]: two on a straight line. */
    static double[][][] measure(TripleForce g, double[] v) {
        double[][][] sum = new double[3][LONG + 1][LONG + 1];
        double[][] post = new double[LONG + 1][M * g.sites]; g.run(v, 3, LONG, post);
        double[][] w = new double[3][M]; double[] c = new double[M];
        for (int a = 1; a <= FAR; a++) {
            int in = Math.round(a / 3f);
            for (int[] turn : TURNS) {
                double[][] p = new double[3][]; int[][] step = new int[3][3], end = new int[3][];
                for (int e = 0; e < 3; e++) { for (int d = 0; d < 3; d++) step[e][d] = turn[d] * ((d == e ? a : 0) - in); p[e] = path(g, v, step[e]); end[e] = ends(g, step[e]); }
                for (int s = 0; s < g.sites; s++) for (int l = 1, y = s; l <= LONG; l++) {
                    y = g.up[3][y];
                    for (int e = 0; e < 3; e++) { System.arraycopy(p[e], M * s, w[e], 0, M); TripleForce.mul(w[e], post[l], M * end[e][s], false); TripleForce.mul(w[e], p[e], M * y, true); }
                    ThreeEnds.cross(w[1], w[2], c); sum[0][l][a] += ThreeEnds.three(w[0], c) / TURNS.length / g.sites;
                }
            }
            for (int d = 0; d < 3; d++) for (int sign = -1; sign <= 1; sign += 2) { int[] step = new int[3]; step[d] = a; step[(d + 1) % 3] = sign * a; pair(g, v, post, step, sum[1], a, 6, w[0]); }
        }
        for (int f = 2; f <= LONG; f++) for (int d = 0; d < 3; d++) { int[] step = new int[3]; step[d] = f; pair(g, v, post, step, sum[2], f, 3, w[0]); }
        return sum;
    }
    static int[] ends(TripleForce g, int[] step) { int[] o = new int[g.sites]; for (int s = 0; s < o.length; s++) o[s] = go(g, s, step); return o; }
    static void pair(TripleForce g, double[] v, double[][] post, int[] step, double[][] sum, int at, int ways, double[] w) {
        double[] p = path(g, v, step); int[] end = ends(g, step);
        for (int s = 0; s < g.sites; s++) for (int l = 1, y = s; l <= LONG; l++) {
            y = g.up[3][y];
            System.arraycopy(p, M * s, w, 0, M); TripleForce.mul(w, post[l], M * end[s], false); TripleForce.mul(w, p, M * y, true); TripleForce.mul(w, post[l], M * s, true);
            sum[l][at] += TripleForce.trace(w) / ways / g.sites;
        }
    }
    static double[][][][] chain(int i, int seed) {
        TripleForce g = new TripleForce(12, 12, B[i], (long) (B[i] * 1000) * 100 + 80 + seed);
        g.sweeps(80);
        double[][][][] out = new double[BINS][3][LONG + 1][LONG + 1];
        for (int n = 0; n < BINS; n++) for (int k = 0; k < EACH; k++) { g.sweeps(2); add(out[n], measure(g, still(g, g.smooth(SMOOTH[i]))), 1); }
        return out;
    }
    static void add(double[][][] x, double[][][] y, double k) { for (int i = 0; i < 3; i++) for (int l = 1; l <= LONG; l++) for (int j = 0; j <= LONG; j++) x[i][l][j] += k * y[i][l][j]; }
    static double v(double[][][] m, int kind, int l, int a) { return Math.log(m[kind][l][a] / m[kind][l + 1][a]); }
    interface Of { double of(double[][][] m); }
    static double[] with(List<double[][][]> w, double[][][] all, Of f) {
        double e = f.of(all), var = 0;
        for (double[][][] o : w) { add(all, o, -1); double z = f.of(all) - e; var += z * z; add(all, o, 1); }
        return new double[]{e, Math.sqrt(var * (w.size() - 1) / w.size())};
    }
    static void check() {
        TripleForce g = new TripleForce(6, 6, 5.7, 7); g.sweeps(20);
        double[][][] m = measure(g, g.u);
        TripleForce name = new TripleForce(6, 6, 0.5, 9); name.sweeps(3); double[] t = new double[M], u = g.u.clone();
        for (int s = 0; s < g.sites; s++) for (int d = 0; d < 4; d++) {
            System.arraycopy(name.u, TripleForce.at(s, 0), t, 0, M);
            TripleForce.mul(t, g.u, TripleForce.at(s, d), false); TripleForce.mul(t, name.u, TripleForce.at(g.up[d][s], 0), true);
            System.arraycopy(t, 0, u, TripleForce.at(s, d), M);
        }
        double[][][] n = measure(g, u); double off = 0;
        for (int k = 0; k < 3; k++) for (int l = 1; l <= LONG; l++) for (int j = 0; j <= LONG; j++) off = Math.max(off, Math.abs(n[k][l][j] - m[k][l][j]));
        System.out.printf("renaming every node changes nothing: off by %.1e%n", off);
        List<double[][][]> diff = new ArrayList<>(IntStream.range(0, 16).parallel().mapToObj(c -> {
            TripleForce h = new TripleForce(6, 6, 5.7, 100 + c); h.sweeps(40); double[][][] o = new double[3][LONG + 1][LONG + 1];
            for (int i = 0; i < 10; i++) { h.sweeps(2); add(o, measure(h, still(h, h.u)), 0.1); add(o, measure(h, h.u), -0.1); }
            return o; }).toList());
        for (int k = 0; k < 2; k++) {
            double a = 0, b = 0, mean = m[k][2][1]; for (double[][][] o : diff) { a += o[k][2][1] / 16; b += o[k][2][1] * o[k][2][1] / 16; }
            System.out.printf("averaged links in time keep the mean, %s ends, a = 1, 2 steps: change %.1e +- %.1e of about %.3f%n", k == 0 ? "three" : "two", a, Math.sqrt((b - a * a) / 15), mean);
        }
    }
    public static void main(String[] args) {
        check();
        if (args.length > 0) return;
        List<double[][][][]> out = IntStream.range(0, B.length * CHAINS).parallel().mapToObj(i -> chain(i / CHAINS, i % CHAINS)).toList();
        System.out.printf("%nGrid 12^4, %d x %d x %d sets of links at each b. Equal sides a sqrt(2). Each column uses loops l to l + 1 steps long in time.%n", CHAINS, BINS, EACH);
        for (int i = 0; i < B.length; i++) {
            List<double[][][]> w = new ArrayList<>(); for (int c = 0; c < CHAINS; c++) w.addAll(List.of(out.get(i * CHAINS + c)));
            double[][][] all = new double[3][LONG + 1][LONG + 1]; for (double[][][] x : w) add(all, x, 1);
            double k = ROOT[i] * ROOT[i], fm = ROOT[i] * 197.327 / 440;
            System.out.printf("%nb = %.1f, a step is %.3f fm%n%-34s%-20s%-20s%-20s%-20s%n", B[i], fm, "", "1-2", "2-3", "3-4", "4-5");
            for (int f = 2; f <= LONG; f++) line(String.format("two, straight, %d", f), w, all, 2, f);
            for (int a = 1; a <= FAR; a++) line(String.format("two, diagonal, %.2f", a * Math.sqrt(2)), w, all, 1, a);
            for (int a = 1; a <= FAR; a++) line(String.format("three, side %.2f = %.2f fm", a * Math.sqrt(2), a * Math.sqrt(2) * fm), w, all, 0, a);
            for (int a = 1; a <= FAR; a++) {
                double full = k * a * (Math.sqrt(6) - 1.5 * Math.sqrt(2)); StringBuilder e = new StringBuilder(String.format("%-34s", String.format("excess, a = %d (lines: %.3f)", a, full))), s = new StringBuilder(String.format("%-34s", "  share"));
                for (int l = 1; l < LONG; l++) { int L = l, A = a; double[] x = with(w, all, m -> v(m, 0, L, A) - 1.5 * v(m, 1, L, A)); e.append(String.format("%-20s", String.format("%.4f +- %.4f", x[0], x[1]))); s.append(String.format("%-20s", String.format("%.2f +- %.2f", x[0] / full, x[1] / full))); }
                System.out.println(e.toString().stripTrailing()); System.out.println(s.toString().stripTrailing());
            }
        }
    }
    static void line(String name, List<double[][][]> w, double[][][] all, int kind, int a) {
        StringBuilder s = new StringBuilder(String.format("%-34s", name));
        for (int l = 1; l < LONG; l++) { int L = l; double[] x = with(w, all, m -> v(m, kind, L, a)); s.append(String.format("%-20s", String.format("%.4f +- %.4f", x[0], x[1]))); }
        System.out.println(s.toString().stripTrailing());
    }
}
