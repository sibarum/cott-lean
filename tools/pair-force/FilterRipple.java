import java.util.*;
import java.util.stream.*;

/**
 * The ripple of SingleForce.java, sent through filters that are made of links.
 * Run: java FilterRipple.java pulse   (a pulse in ordinary time, where turns are small)
 *      java FilterRipple.java check   (the grid with all its fluctuation, where turns are small and the answer is known)
 *      java FilterRipple.java again   (the check once more from other starts, because its scatter was twice what its errors allow)
 *      java FilterRipple.java run     (the same where turns are not small)
 *
 * A filter is a sheet across the way of the ripple. On it the turns on the links along time are nothing, and the two links across the way, y and z, turn together as p f and q f, with one free f for both at each node.
 * So the sheet leaves the direction (p, q) free, and holds the direction across it still. It is a row of wires in which charge moves without cost. Its directions are those whose slope is a fraction.
 * That a filter is such a sheet is put in. What it does to the ripple is not.
 *
 * Expected, written before the first run:
 *  1. What gets through points along (p, q), whatever came in. A ripple along y gets through with size cos(angle), so with a share cos^2(angle) of its energy.
 *  2. What does not get through comes back, and the two shares add to 1.
 *  3. Two crossed filters let nothing through. A third at 45 degrees between them lets through a quarter of what passed the first.
 *  4. On the fluctuating grid: the same as for small turns, whatever b is above the change, with errors of a few percent. This can fail, because f fills the directions it should not when its turns are large.
 *  Changed after the first run, which had errors of 8%: a narrower grid, more flips and more data. The energy of the pulse was off by 0.6% and is now the one that the steps keep.
 *  What this cannot show: that one light goes one way and never both. Everything here is an average.
 */
public class FilterRipple {
    static final int LX = 12, LY = 4, T = 24, S = LX * LY * LY, V = S * T;
    static final int[][] up = new int[4][V], dn = new int[4][V];
    static { int[] n = {LX, LY, LY, T}, st = {1, LX, LX * LY, S}; for (int d = 0; d < 4; d++) for (int x = 0; x < V; x++) { int k = x / st[d] % n[d]; up[d][x] = x + ((k + 1) % n[d] - k) * st[d]; dn[d][x] = x + ((k + n[d] - 1) % n[d] - k) * st[d]; } }
    final double[][] c = new double[4][V], s = new double[4][V]; final double b; final SplittableRandom r; final int[][] sheet = new int[LX][]; double step = 0.8; long tried, taken;
    /** filters: {place, p, q}. A wall, where nothing gets through, stands at place 0, so that no ripple goes round the back. */
    FilterRipple(double b, long seed, int[][] filters) { this.b = b; r = new SplittableRandom(seed); for (double[] a : c) Arrays.fill(a, 1); sheet[0] = new int[]{0, 0}; for (int[] f : filters) sheet[f[0]] = new int[]{f[1], f[2]}; }
    void sweep(boolean flip) {
        double[] o = new double[2];
        for (int d = 0; d < 4; d++) for (int x = 0; x < V; x++) {
            if (d > 0 && sheet[x % LX] != null) { if (d == 1) for (int k = flip ? 3 : 0; k < 4; k++) pair(x, sheet[x % LX]); continue; }
            SingleForce.sides(c, s, up, dn, d, x, 4, o); double m = Math.hypot(o[0], o[1]); if (m < 1e-12) continue; double a = o[0] / m, e = o[1] / m;
            if (flip) { double p = a * a - e * e, q = 2 * a * e, C = c[d][x], Z = s[d][x], C2 = p * C + q * Z, S2 = q * C - p * Z, n = 1 / Math.hypot(C2, S2); c[d][x] = C2 * n; s[d][x] = S2 * n; }
            else { double k = b * m, tau = 1 + Math.sqrt(1 + 4 * k * k), rho = (tau - Math.sqrt(2 * tau)) / (2 * k), R = (1 + rho * rho) / (2 * rho), w;
                while (true) { double z = Math.cos(Math.PI * r.nextDouble()); w = (1 + R * z) / (R + z); double h = k * (R - w), u = 1 - r.nextDouble(); if (h * (2 - h) > u || Math.log(h / u) + 1 >= h) break; }
                w = Math.max(-1, Math.min(1, w)); double v = Math.sqrt(1 - w * w); if (r.nextBoolean()) v = -v; c[d][x] = a * w - e * v; s[d][x] = a * v + e * w; }
        }
    }
    /** Cosines of all squares that hold link y or z at x, the one that holds both counted once. */
    double near(int x) { double[] o = new double[2]; double t = 0; for (int d = 1; d < 3; d++) { SingleForce.sides(c, s, up, dn, d, x, 4, o); t += c[d][x] * o[0] + s[d][x] * o[1]; } return t - square(1, 2, x)[0]; }
    double[] square(int i, int j, int x) { int a = up[i][x], g = up[j][x]; double p = c[i][x] * c[j][a] - s[i][x] * s[j][a], q = c[i][x] * s[j][a] + s[i][x] * c[j][a], u = p * c[i][g] + q * s[i][g], v = q * c[i][g] - p * s[i][g]; return new double[]{u * c[j][x] + v * s[j][x], v * c[j][x] - u * s[j][x]}; }
    /** A step of the one free turn of a sheet at x. */
    void pair(int x, int[] pq) {
        if (pq[0] == 0 && pq[1] == 0) return; double old = near(x), C1 = c[1][x], S1 = s[1][x], C2 = c[2][x], S2 = s[2][x], f = step * (2 * r.nextDouble() - 1); rot(1, x, pq[0] * f); rot(2, x, pq[1] * f); tried++;
        if (r.nextDouble() < Math.exp(b * (near(x) - old))) taken++; else { c[1][x] = C1; s[1][x] = S1; c[2][x] = C2; s[2][x] = S2; }
    }
    void rot(int d, int x, double f) { double C = Math.cos(f), Z = Math.sin(f), p = c[d][x] * C - s[d][x] * Z, q = c[d][x] * Z + s[d][x] * C, n = 1 / Math.hypot(p, q); c[d][x] = p * n; s[d][x] = q * n; }
    /** What comes in at places 3 and 4 against what goes out at 8 and 9: [in y or z][out y or z], for the slowest wave in time. */
    double[][] through() {
        double[][][] w = new double[LX][2][2]; for (int x = 0; x < V; x++) { int pos = x % LX; if (pos != 3 && pos != 4 && pos != 8 && pos != 9) continue; double h = 2 * Math.PI * (x / S) / T, C = Math.cos(h), Z = Math.sin(h); for (int f = 0; f < 2; f++) { double v = square(3, f + 1, x)[1]; w[pos][f][0] += v * C; w[pos][f][1] += v * Z; } }
        double[][] m = new double[2][2]; for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) for (int z = 0; z < 2; z++) m[i][j] += (w[3][i][z] + w[4][i][z]) * (w[8][j][z] + w[9][j][z]) / (T * LY * LY); return m;
    }
    /** The same for turns so small that sines are angles: solved exactly, times b. */
    static double[][] known(int[][] filters) {
        int n = 2 * (LX - 1); double w = Math.pow(2 * Math.sin(Math.PI / T), 2); double[][] K = new double[n][n]; for (int x = 0; x < LX - 1; x++) for (int f = 0; f < 2; f++) { int i = 2 * x + f; K[i][i] = 2 + w; if (x > 0) K[i][i - 2] = -1; if (x < LX - 2) K[i][i + 2] = -1; }
        for (int[] q : filters) { int i = 2 * (q[0] - 1); double h = 1e9 / (q[1] * q[1] + q[2] * q[2]); K[i][i] += h * q[2] * q[2]; K[i + 1][i + 1] += h * q[1] * q[1]; K[i][i + 1] -= h * q[1] * q[2]; K[i + 1][i] -= h * q[1] * q[2]; }
        double[][] out = new double[2][2]; for (int f = 0; f < 2; f++) { double[] v = new double[n]; v[2 * 2 + f] = v[2 * 3 + f] = 1; double[] u = solve(K, v); for (int j = 0; j < 2; j++) out[f][j] = w * (u[2 * 7 + j] + u[2 * 8 + j]); } return out;
    }
    static double[] solve(double[][] A, double[] v) { int n = v.length; double[][] a = new double[n][]; for (int i = 0; i < n; i++) { a[i] = Arrays.copyOf(A[i], n + 1); a[i][n] = v[i]; }
        for (int i = 0; i < n; i++) { int p = i; for (int k = i; k < n; k++) if (Math.abs(a[k][i]) > Math.abs(a[p][i])) p = k; double[] t = a[i]; a[i] = a[p]; a[p] = t; for (int k = 0; k < n; k++) if (k != i) { double f = a[k][i] / a[i][i]; for (int j = i; j <= n; j++) a[k][j] -= f * a[i][j]; } }
        double[] x = new double[n]; for (int i = 0; i < n; i++) x[i] = a[i][n] / a[i][i]; return x; }

    static final int[][][] SETS = {{}, {{6, 1, 0}}, {{6, 2, 1}}, {{6, 1, 1}}, {{5, 1, 0}, {7, 0, 1}}, {{5, 1, 0}, {6, 1, 1}, {7, 0, 1}}};
    static final String[] NAMES = {"none", "0 degrees", "26.6 degrees", "45 degrees", "0 then 90", "0, 45, 90"};
    static void grid(double[] bs, int chains, int per, double step, int seed) {
        int bins = 20, n = SETS.length; double[][][][] all = IntStream.range(0, bs.length * n * chains).parallel().mapToObj(i -> { FilterRipple f = new FilterRipple(bs[i / chains / n], seed + i, SETS[i / chains % n]); f.step = step; double[][][] o = new double[bins][2][2]; for (int k = 0; k < 400; k++) f.sweep(k % 2 == 1);
            for (int a = 0; a < bins; a++) for (int k = 0; k < per; k++) { f.sweep(false); for (int j = 0; j < 4; j++) f.sweep(true); double[][] m = f.through(); for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) o[a][u][v] += m[u][v] / per; } if (f.tried > 0 && i % chains == 0) System.err.printf("b %.2f %s: %.0f%% of sheet steps taken%n", f.b, NAMES[i / chains % n], 100.0 * f.taken / f.tried); return o; }).toArray(double[][][][]::new);
        for (int j = 0; j < bs.length; j++) { double[] none = null; System.out.printf("%nb = %.2f: size that gets through, over that with no filter. in -> out. Known: small turns, solved exactly%n", bs[j]); double base = known(SETS[0])[0][0];
            for (int k = 0; k < n; k++) { int N = bins * chains; double[][][] l = new double[N][][]; for (int i = 0; i < chains; i++) System.arraycopy(all[(j * n + k) * chains + i], 0, l, i * bins, bins); double[][] kn = known(SETS[k]);
                if (k == 0) { none = stat(l, 0, 0, 1, 1); System.out.printf("  none: %.5f +- %.5f, known %.5f / b%n", none[0], none[1], base); }
                System.out.printf("  %-13s", NAMES[k]); for (int[] p : new int[][]{{0, 0}, {0, 1}, {1, 0}, {1, 1}}) { double[] v = stat(l, p[0], p[1], p[0], p[1]); double q = v[0] / none[0]; System.out.printf("  %s->%s %6.3f +- %.3f (%.3f)", "yz".charAt(p[0]), "yz".charAt(p[1]), q, Math.hypot(v[1] / none[0], q * none[1] / none[0]), kn[p[0]][p[1]] / base); } System.out.println(); } }
    }
    /** Mean and error of an entry, averaged with another. */
    static double[] stat(double[][][] l, int a, int b, int c, int d) { double m = 0, v = 0; for (double[][] x : l) m += (x[a][b] + x[c][d]) / 2 / l.length; for (double[][] x : l) v += Math.pow((x[a][b] + x[c][d]) / 2 - m, 2); return new double[]{m, Math.sqrt(v / l.length / (l.length - 1))}; }

    static String way(double[][] a, int from, int to, double share) { double ay = 0, az = 0, yz = 0; for (int x = from; x < to; x++) { ay += a[0][x] * a[0][x]; az += a[1][x] * a[1][x]; yz += a[0][x] * a[1][x]; } return share < 1e-6 ? "-" : String.format("%.2f", Math.toDegrees(0.5 * Math.atan2(2 * yz, ay - az))); }
    /** A pulse along y in ordinary time on a long line, past sheets 200 apart. Shares of the energy, and the direction, after it has passed the last sheet and before anything that bounced between sheets gets there. */
    static void pulse(String name, int[][] pq) {
        int n = 2400; double h = 0.5; double[][] a = new double[2][n], v = new double[2][n]; for (int x = 1; x < n; x++) { a[0][x] = Math.exp(-Math.pow((x - 700) / 25.0, 2)) * Math.cos(0.3 * (x - 700)); }
        // moving to the right: the speed of the turn is the shape half a step later, by the wave's own rate
        double w = 2 * Math.asin(h * Math.sin(0.15)) / h, sp = Math.cos(0.15) / Math.cos(w * h / 2); for (int x = 1; x < n; x++) { double y = x - 700 - sp * h / 2, z = x - 700 + sp * h / 2; v[0][x] = (Math.exp(-y * y / 625) * Math.cos(0.3 * (x - 700) - w * h / 2) - Math.exp(-z * z / 625) * Math.cos(0.3 * (x - 700) + w * h / 2)) / h; }
        int[] at = new int[pq.length]; for (int i = 0; i < at.length; i++) at[i] = 1000 + 200 * i; int last = at.length == 0 ? 1000 : at[at.length - 1]; double all = energy(a, v, 0, n);
        int steps = (int) ((last + 150 - 700) / sp / h); for (int t = 0; t < steps; t++) { for (int f = 0; f < 2; f++) for (int x = 1; x < n - 1; x++) v[f][x] += h * (a[f][x - 1] + a[f][x + 1] - 2 * a[f][x]);
            for (int i = 0; i < at.length; i++) { double p = pq[i][0], q = pq[i][1], d = (v[0][at[i]] * p + v[1][at[i]] * q) / (p * p + q * q); v[0][at[i]] = d * p; v[1][at[i]] = d * q; } for (int f = 0; f < 2; f++) for (int x = 1; x < n - 1; x++) a[f][x] += h * v[f][x]; }
        double out = energy(a, v, last, n) / all, back = energy(a, v, 0, last) / all;
        System.out.printf("  %-26s through %.5f  not through %.5f   direction through %s, not through %s%n", name, out, back, way(a, last + 1, n, out), pq.length > 1 ? "(several pieces)" : way(a, 1, last, back));
    }
    static double energy(double[][] a, double[][] v, int from, int to) { double e = 0; for (int f = 0; f < 2; f++) for (int x = from + 1; x < to - 1; x++) { double g = a[f][x + 1] - a[f][x]; e += v[f][x] * v[f][x] + g * (g - 0.5 * (v[f][x + 1] - v[f][x])); } return e; }

    public static void main(String[] z) {
        long t = System.nanoTime(); String m = z.length > 0 ? z[0] : "run";
        if (m.equals("pulse")) { System.out.println("a pulse along y, one wave about 21 steps long"); pulse("no filter", new int[0][]); for (int[] q : new int[][]{{1, 0}, {3, 1}, {2, 1}, {1, 1}, {1, 2}, {0, 1}}) pulse(String.format("(%d, %d)  cos^2 = %.5f", q[0], q[1], 1.0 * q[0] * q[0] / (q[0] * q[0] + q[1] * q[1])), new int[][]{q}); pulse("0 then 90", new int[][]{{1, 0}, {0, 1}}); pulse("0, 45, 90", new int[][]{{1, 0}, {1, 1}, {0, 1}}); pulse("45, 90, 0", new int[][]{{1, 1}, {0, 1}, {1, 0}}); }
        else if (m.equals("check")) grid(new double[]{10}, 2, 500, 0.25, 31000); else if (m.equals("again")) grid(new double[]{10}, 4, 500, 0.25, 52000); else grid(new double[]{1.10, 1.50}, 1, z.length > 1 ? Integer.parseInt(z[1]) : 1000, 0.8, 31000);
        System.out.printf("%n%.0f s%n", (System.nanoTime() - t) / 1e9);
    }
}
