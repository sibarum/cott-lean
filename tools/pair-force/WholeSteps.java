import java.util.*;
import java.util.stream.*;

/**
 * Does the ripple of SingleForce.java come in whole pieces?
 * Run: java WholeSteps.java
 *
 * One wave is taken that crosses the grid once. x is its size at one tick. Nothing says that x has steps, and it has none: it can be any number.
 * The rule for links makes each tick depend on the one before. So for a question f(x), what is left of the answer t ticks later is a sum of terms exp(-E t), and the E are the energies above empty that the wave can have.
 * Five questions are asked together: 1, x, x^2, x^3, x^4. The combinations that fade each with one E of its own are then found from ticks 1 and 2, and again from ticks 2 and 3.
 *
 * Put in: the standard reading that a tick of the grid, which is a step of weight, stands for a tick of ordinary time. Without it these are rates of fading and not energies.
 *
 * Expected, written before the first run:
 *  1. The energies are 0, E, 2E, 3E, 4E, with E = 0.5120 of a wave without mass. Equal steps, and nothing between.
 *  2. What could come out instead: for a turn that is free, 1, 4, 9, 16 times the first. For a wave that can have any energy, no fixed rate: the numbers from ticks 2 and 3 would be lower than those from 1 and 2, for every question.
 *  3. The same at b = 10, 1.5 and 1.1, within a few percent. Near the change pieces could pull on each other, and 2E would be off.
 *  4. The same from questions that are not powers: which of six boxes x is in.
 */
public class WholeSteps {
    static final int L = 12, T = 16, N = 5, LAGS = 4, BOX = 6;
    /** Sizes of the 12 waves (3 ways to go, 2 directions across, 2 places of the crest) at each tick, from smoothed links. */
    static double[][] waves(SingleForce f, int smooth) {
        double[][] C = f.c, S = f.s; double[] o = new double[2];
        for (int k = 0; k < smooth; k++) { double[][] C2 = {new double[f.V], new double[f.V], new double[f.V], C[3]}, S2 = {new double[f.V], new double[f.V], new double[f.V], S[3]};
            for (int d = 0; d < 3; d++) for (int x = 0; x < f.V; x++) { SingleForce.sides(C, S, f.up, f.dn, d, x, 3, o); double p = C[d][x] + 0.25 * o[0], q = S[d][x] + 0.25 * o[1], n = 1 / Math.hypot(p, q); C2[d][x] = p * n; S2[d][x] = q * n; } C = C2; S = S2; }
        double[][] w = new double[12][T]; int S3 = L * L * L; double[] co = new double[L], si = new double[L]; for (int i = 0; i < L; i++) { co[i] = Math.cos(2 * Math.PI * i / L); si[i] = Math.sin(2 * Math.PI * i / L); }
        for (int g = 0; g < 3; g++) { int i = (g + 1) % 3, j = (g + 2) % 3; for (int x = 0; x < f.V; x++) { int a = f.up[i][x], h = f.up[j][x]; double p = C[i][x] * C[j][a] - S[i][x] * S[j][a], q = C[i][x] * S[j][a] + S[i][x] * C[j][a], u = p * C[i][h] + q * S[i][h], v = q * C[i][h] - p * S[i][h], sn = v * C[j][x] - u * S[j][x];
            int[] pos = {x % L, x / L % L, x / (L * L) % L}; for (int m = 0; m < 2; m++) { int k = (g + 1 + m) % 3; w[4 * g + 2 * m][x / S3] += sn * co[pos[k]]; w[4 * g + 2 * m + 1][x / S3] += sn * si[pos[k]]; } } }
        return w;
    }
    /** Sums over ticks and waves: [lag][question][question], first the powers and then the boxes. */
    static double[][][][] chain(double b, long seed, int bins, int per, double size) {
        SingleForce f = new SingleForce(L, T, b, seed, false); for (int i = 0; i < 500; i++) f.sweep(i % 4 != 0); double[][][][] out = new double[bins][LAGS + 1][N + BOX][N + BOX];
        for (int n = 0; n < bins; n++) for (int m = 0; m < per; m++) { f.sweep(false); f.sweep(true); f.sweep(true); f.sweep(true); double[][] w = waves(f, 4); double[][][] q = new double[12][T][N + BOX];
            for (int k = 0; k < 12; k++) for (int t = 0; t < T; t++) { double x = w[k][t] / size, y = 1; for (int i = 0; i < N; i++) { q[k][t][i] = y; y *= x; } q[k][t][N + (x < -1.2 ? 0 : x < -0.5 ? 1 : x < 0 ? 2 : x < 0.5 ? 3 : x < 1.2 ? 4 : 5)] = 1; }
            double z = 1.0 / (12 * T * per); for (int k = 0; k < 12; k++) for (int t = 0; t < T; t++) for (int l = 0; l <= LAGS; l++) { double[] a = q[k][t], c = q[k][(t + l) % T]; for (int i = 0; i < N + BOX; i++) for (int j = 0; j < N + BOX; j++) if ((i < N) == (j < N)) out[n][l][i][j] += z * a[i] * c[j]; } }
        return out;
    }
    /** Energies from lags l and l + 1 on the questions from..to: the rates of the combinations that each fade with one rate. */
    static double[] rates(List<double[][][]> d, int l, int from, int to) { int n = to - from; double[][] A = new double[n][n], B = new double[n][n]; for (double[][][] x : d) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { A[i][j] += (x[l][from + i][from + j] + x[l][from + j][from + i]) / 2 / d.size(); B[i][j] += (x[l + 1][from + i][from + j] + x[l + 1][from + j][from + i]) / 2 / d.size(); }
        double[][] G = new double[n][n]; for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++) { double s = A[i][j]; for (int k = 0; k < j; k++) s -= G[i][k] * G[j][k]; if (i == j) { if (s <= 0) { double[] r = new double[n]; Arrays.fill(r, Double.NaN); return r; } G[i][i] = Math.sqrt(s); } else G[i][j] = s / G[j][j]; }
        double[][] X = new double[n][n]; for (int c = 0; c < n; c++) for (int i = 0; i < n; i++) { double s = B[i][c]; for (int k = 0; k < i; k++) s -= G[i][k] * X[k][c]; X[i][c] = s / G[i][i]; }
        double[][] M = new double[n][n]; for (int r = 0; r < n; r++) for (int i = 0; i < n; i++) { double s = X[r][i]; for (int k = 0; k < i; k++) s -= G[i][k] * M[r][k]; M[r][i] = s / G[i][i]; }
        for (int sweep = 0; sweep < 40; sweep++) for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) { if (Math.abs(M[p][q]) < 1e-15) continue; double h = (M[q][q] - M[p][p]) / (2 * M[p][q]), t = Math.signum(h == 0 ? 1 : h) / (Math.abs(h) + Math.sqrt(h * h + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c; for (int k = 0; k < n; k++) { double a = M[k][p], e = M[k][q]; M[k][p] = c * a - s * e; M[k][q] = s * a + c * e; } for (int k = 0; k < n; k++) { double a = M[p][k], e = M[q][k]; M[p][k] = c * a - s * e; M[q][k] = s * a + c * e; } }
        double[] r = new double[n]; for (int i = 0; i < n; i++) r[i] = -M[i][i]; Arrays.sort(r); for (int i = 0; i < n; i++) r[i] = -r[i] > 0 ? -Math.log(-r[i]) : Double.NaN; return r; }
    static String line(List<double[][][]> d, int l, int from, int to, boolean ratio) { int n = d.size(); double[] a = rates(d, l, from, to); double[][] k = new double[n][]; for (int i = 0; i < n; i++) { List<double[][][]> m = new ArrayList<>(d); m.remove(i); k[i] = rates(m, l, from, to); } StringBuilder o = new StringBuilder();
        for (int e = ratio ? 2 : 1; e < Math.min(5, a.length); e++) { double v = 0, x = ratio ? a[e] / a[1] : a[e]; for (double[] q : k) v += Math.pow((ratio ? q[e] / q[1] : q[e]) - x, 2); v = Math.sqrt(v * (n - 1) / n); o.append(Double.isNaN(v) ? "  lost in noise    " : String.format("  %6.4f +- %.4f", x, v)); } return o.toString(); }

    public static void main(String[] z) {
        long t0 = System.nanoTime(); double[] bs = {10, 1.5, 1.1}; int chains = 10, bins = 2, per = 300; double[] size = new double[3];
        IntStream.range(0, 3).parallel().forEach(j -> { SingleForce f = new SingleForce(L, T, bs[j], 77 + j, false); for (int i = 0; i < 400; i++) f.sweep(i % 4 != 0); double s = 0; int n = 0; for (int m = 0; m < 60; m++) { f.sweep(false); f.sweep(true); f.sweep(true); for (double[] w : waves(f, 4)) for (double x : w) { s += x * x; n++; } } size[j] = Math.sqrt(s / n); });
        double[][][][][] all = IntStream.range(0, 3 * chains).parallel().mapToObj(i -> chain(bs[i / chains], 61000 + i, bins, per, size[i / chains])).toArray(double[][][][][]::new);
        System.out.printf("one wave across %d steps. A wave without mass has E = %.4f%n", L, 2 * SingleForce.asinh(Math.sin(Math.PI / L)));
        for (int j = 0; j < 3; j++) { List<double[][][]> d = new ArrayList<>(); for (int i = 0; i < chains; i++) d.addAll(Arrays.asList(all[j * chains + i])); System.out.printf("%nb = %.2f%n", bs[j]);
            for (int l = 0; l < 3; l++) System.out.printf("  powers, ticks %d-%d: energies   %s%n", l, l + 1, line(d, l, 0, N, false)); for (int l = 0; l < 3; l++) System.out.printf("  powers, ticks %d-%d: over first%s%n", l, l + 1, line(d, l, 0, N, true));
            for (int l = 0; l < 2; l++) System.out.printf("  boxes,  ticks %d-%d: energies   %s%n", l, l + 1, line(d, l, N, N + BOX, false)); }
        System.out.printf("%n%.0f s%n", (System.nanoTime() - t0) / 1e9);
    }
}
