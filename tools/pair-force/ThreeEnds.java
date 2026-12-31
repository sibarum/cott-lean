import java.util.*;
import java.util.stream.IntStream;

/**
 * Three ends on the grid of TripleForce: are they held by three lines that meet, or by separate pulls between each two?
 * Run: java -Xmx2g ThreeEnds.java > three-ends-results.txt        (checks only: java ThreeEnds.java check)
 *
 * The ends sit on the three axes, a, b and c steps from a corner. V3 is their energy, V2 that of two ends at the same places, both from the same links.
 *   Separate pulls:  V3 = half the sum of the three V2, so the excess V3 - sum/2 is 0. The part that falls off as 1/distance and the energy of the ends themselves
 *                    are the same in both, to leading order, so they drop out of the excess.
 *   Lines that meet: far apart the excess is K (Y - P/2). Y is the least length of line joining the three, P the way round them. K is not fitted: it is the pull TripleForce measured.
 *   The share is excess / (K (Y - P/2)): 0 for separate pulls, 1 for lines that meet.
 *
 * Expected, written before the first run, published results quoted from memory:
 *  1. With two ends at one place, V3 is V2 exactly: on triples two ends together are one opposite end. This is algebra, so it checks the program.
 *  2. The share is above 0 for every triangle, and grows with size. Takahashi, Suganuma and others fit lines that meet with nearly the pull of two ends (about 5% less) at
 *     b = 5.7 and 5.8. Alexandrou, de Forcrand and others find separate pulls up to about 0.7 fm and a slow change after. So: well below 1 when small, toward 1 near 1 fm.
 *  3. In fm the share is the same at the three b, within errors.
 * What would count against lines that meet: a share that stays at 0, within errors, for the largest triangles.
 */
public class ThreeEnds {
    static final int M = 18, FAR = 4, LONG = 4, N = FAR + 1, CHAINS = 5, BINS = 4, EACH = 6;
    static final double[] B = {5.7, 5.8, 5.9}, ROOT = {0.402, 0.333, 0.274};     // sqrt(K) from triple-results.txt

    /** o(a, a') = sum of e(a b c) e(a' b' c') x(b, b') y(c, c'). */
    static void cross(double[] x, double[] y, double[] o) {
        for (int a = 0; a < 3; a++) for (int d = 0; d < 3; d++) {
            int b = (a + 1) % 3, c = (a + 2) % 3, e = (d + 1) % 3, f = (d + 2) % 3;
            double re = 0, im = 0;
            for (int k = 0; k < 4; k++) {
                int p = 6 * (k < 2 ? b : c) + 2 * (k % 2 == 0 ? e : f), q = 6 * (k < 2 ? c : b) + 2 * (k % 2 == 0 ? f : e), s = k == 0 || k == 3 ? 1 : -1;
                re += s * (x[p] * y[q] - x[p + 1] * y[q + 1]); im += s * (x[p] * y[q + 1] + x[p + 1] * y[q]);
            }
            o[6 * a + 2 * d] = re; o[6 * a + 2 * d + 1] = im;
        }
    }
    static double three(double[] x, double[] c) { double s = 0; for (int i = 0; i < M; i += 2) s += x[i] * c[i] - x[i + 1] * c[i + 1]; return s / 6; }
    static double two(double[] x, double[] y) { double s = 0; for (int i = 0; i < M; i++) s += x[i] * y[i]; return s / 3; }
    static int at(int a, int b, int c) { return (a * N + b) * N + c; }

    /** Averages over the grid: [0][l][abc] for three ends, [1][l][ab0] for two ends on two axes (b = 0 is one axis). */
    static double[][][] measure(TripleForce g, double[] v) {
        double[][][] sum = new double[2][LONG + 1][N * N * N];
        double[][] post = new double[LONG + 1][M * g.sites]; double[][][] side = new double[3][N][M * g.sites];
        g.run(v, 3, LONG, post);
        for (int d = 0; d < 3; d++) { g.run(v, d, FAR, side[d]); for (int s = 0; s < g.sites; s++) for (int i = 0; i < 3; i++) side[d][0][M * s + 8 * i] = 1; }
        double[][][] w = new double[3][N][M]; double[] c = new double[M];
        for (int s = 0; s < g.sites; s++) for (int l = 1, y = s; l <= LONG; l++) {
            y = g.up[3][y];
            for (int d = 0; d < 3; d++) for (int f = 0, x = s; f <= FAR; f++) {
                System.arraycopy(side[d][f], M * s, w[d][f], 0, M);
                TripleForce.mul(w[d][f], post[l], M * x, false); TripleForce.mul(w[d][f], side[d][f], M * y, true);
                x = g.up[d][x];
            }
            for (int e = 0; e <= FAR; e++) for (int f = 0; f <= FAR; f++) {
                cross(w[1][e], w[2][f], c);
                for (int a = 0; a <= FAR; a++) sum[0][l][at(a, e, f)] += three(w[0][a], c) / g.sites;
                for (int d = 0; d < 3; d++) sum[1][l][at(e, f, 0)] += two(w[d][e], w[(d + 1) % 3][f]) / 3 / g.sites;
            }
        }
        for (double[][] k : sum) for (int l = 1; l <= LONG; l++) k[l] = even(k[l], k == sum[1]);
        return sum;
    }
    /** The same for every order of a, b, c (of a and b for two ends). */
    static double[] even(double[] x, boolean pair) {
        double[] o = new double[x.length];
        for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int c = 0; c < (pair ? 1 : N); c++)
            o[at(a, b, c)] = pair ? (x[at(a, b, 0)] + x[at(b, a, 0)]) / 2
                : (x[at(a, b, c)] + x[at(a, c, b)] + x[at(b, a, c)] + x[at(b, c, a)] + x[at(c, a, b)] + x[at(c, b, a)]) / 6;
        return o;
    }
    static double[][][][] chain(double b, int seed) {
        TripleForce g = new TripleForce(12, 12, b, (long) (b * 1000) * 100 + 50 + seed);
        g.sweeps(80);
        double[][][][] out = new double[BINS][][][];
        for (int i = 0; i < BINS; i++) for (int k = 0; k < EACH; k++) {
            g.sweeps(2);
            double[][][] m = measure(g, g.smooth(10));
            if (k == 0) out[i] = m; else add(out[i], m, 1);
        }
        return out;
    }
    static void add(double[][][] x, double[][][] y, double k) { for (int i = 0; i < 2; i++) for (int l = 1; l <= LONG; l++) for (int j = 0; j < N * N * N; j++) x[i][l][j] += k * y[i][l][j]; }
    static double v(double[][][] m, int kind, int l, int a, int b, int c) { return Math.log(m[kind][l][at(a, b, c)] / m[kind][l + 1][at(a, b, c)]); }
    static double excess(double[][][] m, int l, int a, int b, int c) { return v(m, 0, l, a, b, c) - (v(m, 1, l, a, b, 0) + v(m, 1, l, b, c, 0) + v(m, 1, l, a, c, 0)) / 2; }
    /** {Y, P}: with an angle of 120 degrees or more the lines meet at that end. */
    static double[] lengths(int a, int b, int c) {
        double[] s = {Math.sqrt(a * a + b * b), Math.sqrt(b * b + c * c), Math.sqrt(a * a + c * c)}; Arrays.sort(s);
        double q = s[0] * s[0] + s[1] * s[1], p = s[0] + s[1] + s[2], h = p / 2, area = Math.sqrt(Math.max(0, h * (h - s[0]) * (h - s[1]) * (h - s[2])));
        return new double[]{s[2] * s[2] >= q + s[0] * s[1] ? s[0] + s[1] : Math.sqrt((q + s[2] * s[2]) / 2 + 2 * Math.sqrt(3) * area), p};
    }

    /** Exact checks on a small grid, with rough links. */
    static void check() {
        TripleForce g = new TripleForce(6, 6, 5.7, 7);
        double[][][] m = measure(g, g.u);
        System.out.printf("straight links give 1: off by %.1e%n", Math.max(Math.abs(m[0][2][at(1, 2, 3)] - 1), Math.abs(m[1][2][at(1, 2, 0)] - 1)));
        g.sweeps(5); m = measure(g, g.u);
        double off = 0, one = 0;
        for (int l = 1; l <= LONG; l++) { one = Math.max(one, Math.abs(m[0][l][0] - 1)); for (int a = 1; a <= FAR; a++) off = Math.max(off, Math.abs(m[0][l][at(a, 0, 0)] - m[1][l][at(a, 0, 0)])); }
        System.out.printf("three ends at one place give 1: off by %.1e%ntwo of three at one place are one opposite end: off by %.1e%n", one, off);
        TripleForce name = new TripleForce(6, 6, 0.5, 9); name.sweeps(3);                       // a random turn at every node: its link 0
        double[] t = new double[M], u = g.u.clone();
        for (int s = 0; s < g.sites; s++) for (int d = 0; d < 4; d++) {
            System.arraycopy(name.u, TripleForce.at(s, 0), t, 0, M);
            TripleForce.mul(t, g.u, TripleForce.at(s, d), false); TripleForce.mul(t, name.u, TripleForce.at(g.up[d][s], 0), true);
            System.arraycopy(t, 0, u, TripleForce.at(s, d), M);
        }
        double[][][] n = measure(g, u); off = 0;
        for (int k = 0; k < 2; k++) for (int l = 1; l <= LONG; l++) for (int j = 0; j < N * N * N; j++) off = Math.max(off, Math.abs(n[k][l][j] - m[k][l][j]));
        System.out.printf("renaming every node changes nothing: off by %.1e%n", off);
    }

    public static void main(String[] args) {
        check();
        if (args.length > 0) return;
        List<double[][][][]> out = IntStream.range(0, B.length * CHAINS).parallel().mapToObj(i -> chain(B[i / CHAINS], i % CHAINS)).toList();
        System.out.printf("%nGrid 12^4, %d x %d x %d sets of links at each b. Lengths in steps, side in fm (sqrt(K) = 440 MeV). Energies from loops 1 to 2, 2 to 3 and 3 to 4 steps long in time.%n", CHAINS, BINS, EACH);
        for (int i = 0; i < B.length; i++) {
            List<double[][][]> w = new ArrayList<>(); for (int c = 0; c < CHAINS; c++) w.addAll(List.of(out.get(i * CHAINS + c)));
            double[][][] all = new double[2][LONG + 1][N * N * N]; for (double[][][] x : w) add(all, x, 1);
            double k = ROOT[i] * ROOT[i], fm = ROOT[i] * 197.327 / 440;
            System.out.printf("%nb = %.1f, a step is %.3f fm%n a b c   mean side      Y - P/2   V3 (2-3)   excess, 1-2         2-3               3-4               share, 1-2       2-3              3-4%n", B[i], fm);
            for (int a = 1; a <= FAR; a++) for (int b = 1; b <= a; b++) for (int c = 0; c <= b; c++) {
                if (a - (c == 0 ? b : c) > 1) continue;
                double[] y = lengths(a, b, c); double x = y[0] - y[1] / 2;
                StringBuilder s = new StringBuilder(String.format(" %d %d %d  %.2f = %.2f fm  %.3f    %.3f    ", a, b, c, y[1] / 3, y[1] / 3 * fm, x, v(all, 0, 2, a, b, c))), q = new StringBuilder();
                for (int l = 1; l <= 3; l++) {
                    double e = excess(all, l, a, b, c), var = 0;
                    for (double[][][] o : w) { add(all, o, -1); double z = excess(all, l, a, b, c) - e; var += z * z; add(all, o, 1); }
                    double err = Math.sqrt(var * (w.size() - 1) / w.size());
                    s.append(String.format(" %.4f +- %.4f ", e, err)); q.append(String.format("  %.2f +- %.2f  ", e / (k * x), err / (k * x)));
                }
                System.out.println(s.append(q));
            }
        }
    }
}
