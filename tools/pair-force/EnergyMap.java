import java.io.*;
import java.util.*;
import java.util.stream.*;

/**
 * Where the energy is between two still charges: for turns on triples (the strong force) and on single numbers (the electric one).
 * Run: java -Xmx8g EnergyMap.java strong | electric | electric10      Writes map-<name>.csv, a slice through both charges.
 *
 * The cosine of each unit square near the charges is compared with that far from any. Squares along time say how strong the pull is there, squares in space how strong its magnetic side is.
 * Energy of a place = b x (gain of the squares along time - gain of the squares in space). That is the rule for weak turns. For strong ones a factor of order 1 is left out, so sizes are rough and shapes are not.
 *
 * Strong: loops 3 and 4 ticks long, with smoothed sides, on 12^4 at b = 5.7, where a step is 0.18 fm. Electric: charges held for the whole time of the grid, on 16^3 x 6, at b = 1.1 and b = 10.
 * Each value is at a node: it is the mean over the squares that touch it on both sides.
 *
 * Expected, written before the first run:
 *  1. Electric, b = 10: the map is that of the field of two still charges on this grid, which is solved exactly, within errors. At b = 1.1 too, times one number.
 *  2. Electric: the energy per step half way between the charges falls as they part, to about a quarter from 2 to 4 steps.
 *  3. Strong: it does not. From 4 to 6 steps it stays the same within the errors, near the lasting pull K = 0.16 per step, up to the factor left out.
 *  4. Strong: the line is about as wide as a proton is, a mean distance from its middle of 0.3 to 0.6 fm, and widens slowly.
 *  What would sink B2: no gathering between the charges, so that the middle falls for the strong force as it does for the electric one.
 */
public class EnergyMap {
    static final int[] RS = {2, 4, 6}; static final int Q = 4; // along time and the line; along time, across; in space across the line; in space along it
    /** Sums of loop x square over all places, by where the square is from the first charge: along the line, and across in two ways. */
    static final class Tally { final int L; final double[][][][] m; final double[][] w; final double[] p = new double[Q]; int n; Tally(int L, int kinds) { this.L = L; m = new double[kinds][RS.length][Q][L * L * L]; w = new double[kinds][RS.length]; } }

    /** Fourier sums over the three ways of space, in place. */
    static void wave(double[] re, double[] im, int L, double[] co, double[] si, int sign) { double[] a = new double[L], c = new double[L]; for (int d = 0, st = 1; d < 3; d++, st *= L) for (int x = 0; x < re.length; x++) { if (x / st % L != 0) continue; for (int i = 0; i < L; i++) { a[i] = re[x + i * st]; c[i] = im[x + i * st]; }
        for (int k = 0; k < L; k++) { double u = 0, v = 0; for (int i = 0; i < L; i++) { int j = k * i % L; u += a[i] * co[j] - sign * c[i] * si[j]; v += c[i] * co[j] + sign * a[i] * si[j]; } re[x + k * st] = u; im[x + k * st] = v; } } }
    /** squares: [plane][site], planes 01 02 12 03 13 23. loops: [kind][R][way][site]. mids: for each kind the ticks, from the start of the loop, of the squares along time and of those in space. */
    static void add(Tally y, int L, int T, int[][] up, int[][] dn, double[][] sq, double[][][][] loops, int[][][] mids) {
        int S = L * L * L; double[] co = new double[L], si = new double[L]; for (int i = 0; i < L; i++) { co[i] = Math.cos(2 * Math.PI * i / L); si[i] = Math.sin(2 * Math.PI * i / L); }
        int[][] plane = {{-1, 0, 1, 3}, {0, -1, 2, 4}, {1, 2, -1, 5}}; double[][] c = new double[6][S * T]; for (int x = 0; x < S * T; x++) { for (int d = 0; d < 3; d++) c[plane[d][3]][x] = (sq[plane[d][3]][x] + sq[plane[d][3]][dn[d][x]]) / 2; for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) { double[] q = sq[plane[i][j]]; int a = dn[i][x]; c[plane[i][j]][x] = (q[x] + q[a] + q[dn[j][x]] + q[dn[j][a]]) / 4; } }
        double[][][] cr = new double[6][T][S], ci = new double[6][T][S]; for (int p = 0; p < 6; p++) for (int t = 0; t < T; t++) { System.arraycopy(c[p], t * S, cr[p][t], 0, S); wave(cr[p][t], ci[p][t], L, co, si, 1); }
        for (int d = 0; d < 3; d++) { int e = (d + 1) % 3, f = (d + 2) % 3; int[][] qs = {{plane[d][3]}, {plane[e][3], plane[f][3]}, {plane[e][f]}, {plane[d][e], plane[d][f]}}; for (int q = 0; q < Q; q++) for (int p : qs[q]) { double s = 0; for (double v : sq[p]) s += v; y.p[q] += s / (S * T) / 3; }
            int[] st = {1, L, L * L}; for (int k = 0; k < loops.length; k++) for (int r = 0; r < RS.length; r++) { double[] W = loops[k][r][d]; double s = 0; for (double v : W) s += v; y.w[k][r] += s / (S * T) / 3; double[][] ar = new double[Q][S], ai = new double[Q][S];
                for (int t = 0; t < T; t++) { double[] wr = Arrays.copyOfRange(W, t * S, t * S + S), wi = new double[S]; wave(wr, wi, L, co, si, 1); for (int q = 0; q < Q; q++) { int[] md = mids[k][q < 2 ? 0 : 1]; for (int p : qs[q]) for (int m : md) { double[] u = cr[p][(t + m) % T], v = ci[p][(t + m) % T]; double g = 1.0 / md.length; for (int x = 0; x < S; x++) { ar[q][x] += g * (wr[x] * u[x] + wi[x] * v[x]); ai[q][x] += g * (wr[x] * v[x] - wi[x] * u[x]); } } } }
                for (int q = 0; q < Q; q++) { wave(ar[q], ai[q], L, co, si, -1); for (int a = 0; a < L; a++) for (int b = 0; b < L; b++) for (int g = 0; g < L; g++) y.m[k][r][q][(g * L + b) * L + a] += ar[q][a * st[d] + b * st[e] + g * st[f]] / ((double) S * S * T) / 3; } } }
        y.n++;
    }
    /** Energy map in units of energy per step^3, and the four gains. */
    static double[][] map(List<Tally> l, int k, int r, double b) { int S = l.get(0).m[0][0][0].length; double[][] o = new double[Q + 1][S]; double w = 0, n = 0; double[] p = new double[Q]; for (Tally t : l) { w += t.w[k][r]; n += t.n; for (int q = 0; q < Q; q++) { p[q] += t.p[q]; for (int x = 0; x < S; x++) o[q][x] += t.m[k][r][q][x]; } }
        for (int q = 0; q < Q; q++) for (int x = 0; x < S; x++) { o[q][x] = o[q][x] / w - p[q] / n; o[Q][x] += b * (q < 2 ? 1 : -1) * o[q][x]; } return o; }
    static int far(int a, int L) { return Math.min(a, L - a); }
    /** energy through the plane at x; mean distance (root of mean square) there out to reach; energy on the line there. */
    static double plane(double[] e, int L, int x, int reach) { double s = 0; for (int z = 0; z < L; z++) for (int y = 0; y < L; y++) if (Math.hypot(far(y, L), far(z, L)) <= reach) s += e[(z * L + y) * L + x]; return s; }
    static double wide(double[] e, int L, int x, int reach) { double s = 0, t = 0; for (int z = 0; z < L; z++) for (int y = 0; y < L; y++) { double h = Math.hypot(far(y, L), far(z, L)); if (h <= reach) { double v = e[(z * L + y) * L + x]; s += v; t += v * h * h; } } return Math.sqrt(t / s); }
    /** Mean over the four nodes at a distance y across, in the two ways. */
    static double ring(double[] e, int L, int x, int y) { int o = (L - y) % L; return (e[y * L + x] + e[o * L + x] + e[y * L * L + x] + e[o * L * L + x]) / 4; }
    interface Of { double of(List<Tally> l); }
    static String jack(List<Tally> l, Of f) { double a = f.of(l), v = 0; int n = l.size(); for (int i = 0; i < n; i++) { List<Tally> m = new ArrayList<>(l); m.remove(i); double d = f.of(m) - a; v += d * d; } return String.format("%8.5f +- %.5f", a, Math.sqrt(v * (n - 1) / n)); }

    /** Energy of the field of two still charges on a grid, solved exactly, for strength 1/b = 1. Averaged to the nodes in the same way. */
    static double[] exact(int L, int R) { int S = L * L * L; double[] g = new double[S], co = new double[L], si = new double[L]; for (int i = 0; i < L; i++) { co[i] = Math.cos(2 * Math.PI * i / L); si[i] = Math.sin(2 * Math.PI * i / L); } double[] re = new double[S], im = new double[S];
        re[0] = 1; re[R] -= 1; wave(re, im, L, co, si, 1); for (int x = 0; x < S; x++) { double q = 0; for (int d = 0, k = x; d < 3; d++, k /= L) q += 2 - 2 * co[k % L]; if (x == 0) { re[x] = im[x] = 0; } else { re[x] /= q; im[x] /= q; } } wave(re, im, L, co, si, -1); for (int x = 0; x < S; x++) g[x] = re[x] / S;
        double[] e = new double[S]; for (int x = 0; x < S; x++) for (int d = 0, st = 1; d < 3; d++, st *= L) { int k = x / st % L, a = x + ((k + 1) % L - k) * st, c = x + ((k + L - 1) % L - k) * st; e[x] += (Math.pow(g[a] - g[x], 2) + Math.pow(g[x] - g[c], 2)) / 4; } return e; }

    static Tally strong(long seed, int warm, int count) {
        int L = 12, T = 12; TripleForce f = new TripleForce(L, T, 5.7, seed); f.sweeps(warm); Tally y = new Tally(L, 3); int V = f.sites, M = 18; int[] ls = {3, 3, 4}; double[][] calm = new double[5][M * V], side = new double[7][M * V], post = new double[5][M * V]; double[] t = new double[M];
        for (int n = 0; n < count; n++) { f.sweeps(1); double[][] sq = new double[6][V]; int[][] pl = {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}}; for (int p = 0; p < 6; p++) for (int s = 0; s < V; s++) { int d = pl[p][0], e = pl[p][1]; TripleForce.one(t); TripleForce.mul(t, f.u, TripleForce.at(s, d), false); TripleForce.mul(t, f.u, TripleForce.at(f.up[d][s], e), false); TripleForce.mul(t, f.u, TripleForce.at(f.up[e][s], d), true); TripleForce.mul(t, f.u, TripleForce.at(s, e), true); sq[p][s] = TripleForce.trace(t); }
            double[] v = f.smooth(10); f.run(v, 3, 4, post); f.run(calm(f, v), 3, 4, calm); double[][][][] W = new double[3][RS.length][3][V]; for (int d = 0; d < 3; d++) { f.run(v, d, 6, side); for (int r = 0; r < RS.length; r++) for (int s = 0; s < V; s++) { int x = s; for (int i = 0; i < RS[r]; i++) x = f.up[d][x]; for (int k = 0; k < 3; k++) { double[][] po = k == 0 ? post : calm; int z = s; for (int i = 0; i < ls[k]; i++) z = f.up[3][z];
                System.arraycopy(side[RS[r]], M * s, t, 0, M); TripleForce.mul(t, po[ls[k]], M * x, false); TripleForce.mul(t, side[RS[r]], M * z, true); TripleForce.mul(t, po[ls[k]], M * s, true); W[k][r][d][s] = TripleForce.trace(t); } } }
            add(y, L, T, f.up, f.down, sq, W, new int[][][]{{{1}, {1, 2}}, {{1}, {1, 2}}, {{1, 2}, {2}}}); }
        return y;
    }
    /** Each link along time as the mean of 12 fresh draws, with all else held. Loops made of these have the same mean and waver less. Right for squares that hold none of those links, so for nodes 2 or more steps from both charges. */
    static double[] calm(TripleForce f, double[] v) { int M = 18; double[] o = v.clone(), s = new double[M], t = new double[M], w = new double[M], q = new double[4], g = new double[4], h = new double[M]; for (int x = 0; x < f.sites; x++) { f.around(f.u, x, 3, 4, s, t); int k = TripleForce.at(x, 3); System.arraycopy(f.u, k, h, 0, M); double[] m = new double[M]; for (int i = 0; i < 12; i++) { f.turn(h, 0, s, TripleForce.FRESH, w, q, g); for (int j = 0; j < M; j++) m[j] += h[j] / 12; } System.arraycopy(m, 0, o, k, M); } return o; }
    static Tally electric(double b, long seed, int warm, int count) {
        int L = 16, T = 6, S = L * L * L; SingleForce f = new SingleForce(L, T, b, seed, false); for (int i = 0; i < warm; i++) f.sweep(i % 4 != 0); Tally y = new Tally(L, 1);
        for (int n = 0; n < count; n++) { f.sweep(false); for (int i = 0; i < 3; i++) f.sweep(true); double[][] sq = new double[6][f.V]; int[][] pl = {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}}; for (int p = 0; p < 6; p++) { int i = pl[p][0], j = pl[p][1]; for (int x = 0; x < f.V; x++) { int a = f.up[i][x], h = f.up[j][x]; double u = f.c[i][x] * f.c[j][a] - f.s[i][x] * f.s[j][a], v = f.c[i][x] * f.s[j][a] + f.s[i][x] * f.c[j][a], w = u * f.c[i][h] + v * f.s[i][h], z = v * f.c[i][h] - u * f.s[i][h]; sq[p][x] = w * f.c[j][x] + z * f.s[j][x]; } }
            double[] C = new double[S], D = new double[S]; for (int x = 0; x < S; x++) { double p = 1, q = 0; for (int t = 0; t < T; t++) { int k = x + t * S; double a = p * f.c[3][k] - q * f.s[3][k]; q = p * f.s[3][k] + q * f.c[3][k]; p = a; } C[x] = p; D[x] = q; }
            double[][][][] W = new double[1][RS.length][3][f.V]; for (int d = 0; d < 3; d++) for (int r = 0; r < RS.length; r++) for (int x = 0; x < S; x++) { int z = x; for (int i = 0; i < RS[r]; i++) z = f.up[d][z]; double v = C[x] * C[z] + D[x] * D[z]; for (int t = 0; t < T; t++) W[0][r][d][x + t * S] = v; }
            add(y, L, T, f.up, f.dn, sq, W, new int[][][]{{{0}, {0}}}); }
        return y;
    }
    public static void main(String[] z) throws IOException {
        long t0 = System.nanoTime(); String how = z[0]; boolean st = how.equals("strong"); double b = st ? 5.7 : how.equals("electric") ? 1.1 : 10; int L = st ? 12 : 16, jobs = 16, count = z.length > 1 ? Integer.parseInt(z[1]) : st ? 60 : 250;
        List<Tally> l = IntStream.range(0, jobs).parallel().mapToObj(i -> st ? strong(83000 + i, 60, count) : electric(b, 84000 + i, 400, count)).toList(); int reach = L / 2 - 1;
        System.out.printf("%s, b = %.1f, %d^3 of space, %d pictures%n", how, b, L, jobs * count);
        PrintWriter out = new PrintWriter("map-" + how + ".csv"); out.println("R,x,y,energy,exact");
        for (int k = 0; k < (st ? 3 : 1); k++) for (int r = k == 0 ? 0 : 1; r < RS.length; r++) { int K = k, R = RS[r], ri = r, mid = R / 2; double[] ex = st ? null : exact(L, R); System.out.printf("%n %d steps apart%s%n", R, !st ? "" : ", loop " + (k == 2 ? 4 : 3) + " ticks long" + (k == 0 ? "" : ", calmed"));
            for (int a : new int[]{3, 4, reach}) System.out.printf("  out to %d: energy per step half way %s%s   part along the line %s%n", a, jack(l, m -> plane(map(m, K, ri, b)[Q], L, mid, a)), st ? "" : String.format(" (exact x 1/b %8.5f)", plane(ex, L, mid, a) / b), jack(l, m -> b * plane(map(m, K, ri, b)[0], L, mid, a)));
            for (int a : new int[]{3, 4}) System.out.printf("  out to %d: how wide half way        %s%s   part along the line %s%n", a, jack(l, m -> wide(map(m, K, ri, b)[Q], L, mid, a)), st ? "" : String.format(" (exact       %8.5f)", wide(ex, L, mid, a)), jack(l, m -> wide(map(m, K, ri, b)[0], L, mid, a)));
            System.out.printf("  by distance from the line half way: all, then the part along the line%n");
            for (int y = 0; y <= 5; y++) { int Y = y; System.out.printf("    %d  %s%s   %s%n", y, jack(l, m -> ring(map(m, K, ri, b)[Q], L, mid, Y)), st ? "" : String.format(" (exact x 1/b %8.5f)", ring(ex, L, mid, y) / b), jack(l, m -> b * ring(map(m, K, ri, b)[0], L, mid, Y))); }
            if (k == 0) { double[] e = map(l, K, r, b)[Q]; for (int y = -reach; y <= reach; y++) for (int x = -3; x <= R + 3; x++) { int i = Math.floorMod(y, L) * L + Math.floorMod(x, L), j = Math.floorMod(y, L) * L * L + Math.floorMod(x, L); out.printf("%d,%d,%d,%.6f,%s%n", R, x, y, (e[i] + e[j]) / 2, st ? "" : String.format("%.6f", ex[i] / b)); } } }
        out.close(); System.out.printf("%n%.0f s%n", (System.nanoTime() - t0) / 1e9);
    }
}
