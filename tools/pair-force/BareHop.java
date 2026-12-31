import java.nio.file.*;
import java.util.*;
import java.util.stream.IntStream;

/**
 * MovingEnds with the added term taken out of the hop, to see whether the mass of three depends on it.
 * Run: java -Xmx6g -Djava.util.concurrent.ForkJoinPool.common.parallelism=15 BareHop.java 5.7 > bare-hop-5.70.txt   (13 minutes)
 *      java -Xmx5g -Djava.util.concurrent.ForkJoinPool.common.parallelism=7 BareHop.java 5.93 > bare-hop-5.93.txt    (about an hour, 8 threads for memory)
 * Checks only: java BareHop.java check. Masses again from the kept data: java BareHop.java read 5.7
 *
 * The hop is the naive one of AlgebraicPhysics/Doublers.lean: 1/2 of the sum of g_m [U f(x + m) - U* f(x - m)], plus m f(x). Nothing is added to lift the 16 copies. Turning the spin
 * by g_0^x g_1^y g_2^z g_3^t at each node makes the four spin parts independent and alike. One is kept ("staggered"): one triple of numbers at a node, with signs, and 4 kinds of particle.
 * Its left-right symmetry (the part that is left) keeps an end without mass at m = 0. So there is no h0 to search for, which is the tuning in MovingEnds.
 *
 * Read from the grid: the lightest pair (pion); a pair with spins along each other (rho) in two forms, which agree only when steps are small; three ends (proton).
 * Rho and proton come with a second state whose sign alternates in time, so two masses are fitted.
 *
 * Two steps: b = 5.7 on 12^3 x 24 and b = 5.93 on 18^3 x 36, both about 2.1 fm wide. For our earlier hop at b = 5.93, published tables are used (GF11, hep-lat/9405003).
 *
 * Fixed before the first run: pairs and three from times 4 to 10 at 5.7 and 6 to 14 at 5.93 (pion 6 to 11 and 9 to 16), spread-out start, one-node finish. The first form of rho is the one compared.
 *
 * Expected, written before the first run, from memory: at b = 5.7 the masses per step are well above those of MovingEnds (rho near 0.9 to 1.0 against 0.6), and proton/rho is higher, about 1.5.
 * At 5.93 the two hops are closer. The pion mass squared goes to zero with m by itself.
 * For the added term as scaffolding: proton/rho of the two hops, at the same pion/rho, comes closer from 5.7 to 5.93. Against: the gap stays the same or grows, by more than the errors.
 */
public class BareHop {
    static final int F = 6, CHAINS = 16, REST = 10, KINDS = 4; static final double SPREAD = 0.25; static final int SPREADS = 3;
    static final double[] MASS = {0.02, 0.04, 0.08, 0.16}; static final String[] NAME = {"pion", "rho", "rho, 2nd form", "proton"};
    final TripleForce g; double[] u; final int n, X, T; final int[][] half = new int[2][];

    BareHop(TripleForce g, double[] v) {
        this.g = g; n = g.sites; X = g.size[0]; T = g.size[3]; u = v.clone(); int[] c = new int[2]; half[0] = new int[n / 2]; half[1] = new int[n / 2];
        for (int s = 0; s < n; s++) {
            int[] at = place(s); int odd = at[0] + at[1] + at[2] + at[3] & 1; half[odd][c[odd]++] = s;
            for (int d = 0, before = 0; d < 4; before += at[d++]) { double k = 0.5 * (before % 2 == 0 ? 1 : -1) * (d == 3 && at[3] == T - 1 ? -1 : 1); for (int i = 0; i < 18; i++) u[TripleForce.at(s, d) + i] *= k; }
        }
    }
    int[] place(int s) { return new int[]{s % X, s / X % X, s / X / X % X, s / X / X / X}; }

    static void add(double[] u, int k, double[] f, int p, double[] o, int at, double c) {
        for (int r = 0; r < 3; r++, k += 6) {
            o[at + 2 * r] += c * (u[k] * f[p] - u[k + 1] * f[p + 1] + u[k + 2] * f[p + 2] - u[k + 3] * f[p + 3] + u[k + 4] * f[p + 4] - u[k + 5] * f[p + 5]);
            o[at + 2 * r + 1] += c * (u[k] * f[p + 1] + u[k + 1] * f[p] + u[k + 2] * f[p + 3] + u[k + 3] * f[p + 2] + u[k + 4] * f[p + 5] + u[k + 5] * f[p + 4]);
        }
    }
    static void addBack(double[] u, int k, double[] f, int p, double[] o, int at, double c) {
        for (int r = 0; r < 3; r++, k += 2) {
            o[at + 2 * r] += c * (u[k] * f[p] + u[k + 1] * f[p + 1] + u[k + 6] * f[p + 2] + u[k + 7] * f[p + 3] + u[k + 12] * f[p + 4] + u[k + 13] * f[p + 5]);
            o[at + 2 * r + 1] += c * (u[k] * f[p + 1] - u[k + 1] * f[p] + u[k + 6] * f[p + 3] - u[k + 7] * f[p + 2] + u[k + 12] * f[p + 5] - u[k + 13] * f[p + 4]);
        }
    }
    void hop(double[] f, double[] o, int which) {
        double[] a = new double[F];
        for (int x : half[which]) {
            Arrays.fill(a, 0);
            for (int d = 0; d < 4; d++) { int y = g.down[d][x]; add(u, TripleForce.at(x, d), f, F * g.up[d][x], a, 0, 1); addBack(u, TripleForce.at(y, d), f, F * y, a, 0, -1); }
            System.arraycopy(a, 0, o, F * x, F);
        }
    }
    double dot(double[] a, double[] b) { double o = 0; for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) o += a[i] * b[i]; return o; }

    int steps;
    /** D f = s for every m at once, for s on even nodes: (m^2 - hop hop) y = s, then f = m y - hop y. */
    double[][] solve(double[] s, double[] mass, double small) {
        int N = F * n, K = mass.length; double base = mass[0] * mass[0]; double[][] y = new double[K][N], p = new double[K][]; double[] r = s.clone(), t = new double[N], q = new double[N];
        double[] z = new double[K], old = new double[K], shift = new double[K]; Arrays.fill(z, 1); Arrays.fill(old, 1);
        for (int k = 0; k < K; k++) { p[k] = s.clone(); shift[k] = mass[k] * mass[k] - base; }
        double rr = dot(r, r), goal = small * small * rr, a0 = 1, b0 = 0;
        for (steps = 0; steps < 5000 && rr > goal; steps++) {
            hop(p[0], t, 1); hop(t, q, 0);
            for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) q[i] = base * p[0][i] - q[i];
            double a = rr / dot(p[0], q); double[] next = new double[K];
            for (int k = 0; k < K; k++) {
                next[k] = z[k] * old[k] * a0 / (a * b0 * (old[k] - z[k]) + old[k] * a0 * (1 + shift[k] * a)); double c = a * next[k] / z[k];
                double[] Y = y[k], P = p[k]; for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) Y[i] += c * P[i];
            }
            for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) r[i] -= a * q[i];
            double now = dot(r, r), b = now / rr; rr = now;
            for (int k = 0; k < K; k++) { double e = next[k] / z[k], c = b * e * e, w = next[k]; double[] P = p[k]; for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) P[i] = w * r[i] + c * P[i]; old[k] = z[k]; z[k] = next[k]; }
            a0 = a; b0 = b;
        }
        if (rr > goal) throw new IllegalStateException("no answer in 5000 steps");
        for (int k = 0; k < K; k++) { hop(y[k], t, 1); for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) y[k][i] *= mass[k]; for (int x : half[1]) for (int i = F * x; i < F * x + F; i++) y[k][i] = -t[i]; }
        return y;
    }
    /** Spread by two nodes at a time, so that it stays on nodes of the same kind. */
    double[] spread(double[] v, double[] f, int times, int time) {
        int space = n / T; double k = 1 / (1 + 6 * SPREAD);
        for (int i = 0; i < times; i++) {
            double[] o = new double[f.length], w = new double[F];
            for (int x = time * space; x < (time + 1) * space; x++) {
                for (int c = 0; c < F; c++) o[F * x + c] += k * f[F * x + c];
                for (int d = 0; d < 3; d++) {
                    int a = g.up[d][x], b = g.down[d][x], e = g.down[d][b];
                    Arrays.fill(w, 0); add(v, TripleForce.at(a, d), f, F * g.up[d][a], w, 0, 1); add(v, TripleForce.at(x, d), w, 0, o, F * x, k * SPREAD);
                    Arrays.fill(w, 0); addBack(v, TripleForce.at(e, d), f, F * e, w, 0, 1); addBack(v, TripleForce.at(b, d), w, 0, o, F * x, k * SPREAD);
                }
            }
            f = o;
        }
        return f;
    }
    /** [m][object][time from the start], start spread round a node with even places. */
    double[][][] objects(double[] v, int from, int times, double[] mass, double small) {
        double[][][] S = new double[3][][], o = new double[mass.length][KINDS][T]; int[] at = place(from); double[] G = new double[18];
        for (int c = 0; c < 3; c++) { double[] s = new double[F * n]; s[F * from + 2 * c] = 1; S[c] = solve(spread(v, s, times, at[3]), mass, small); }
        for (int x = 0; x < n; x++) {
            for (int k = 0; k < mass.length; k++) { for (int i = 0; i < 3; i++) for (int j = 0; j < F; j++) G[6 * i + j] = S[i][k][F * x + j]; count(o[k], G, place(x), at[3]); }
        }
        for (double[][] m : o) fold(m);
        return o;
    }

    // ---- The same for several starts at once. They share the links, which is what takes the time: about ten times faster when all threads run.
    // A field is [node of one half][6 numbers][start], in single precision. Compared with objects() in the checks.

    int[] slot; int[][][] near; float[][] links;
    void pack() {
        slot = new int[n]; near = new int[2][8][n / 2]; links = new float[2][72 * (n / 2)];
        for (int h = 0; h < 2; h++) for (int i = 0; i < n / 2; i++) slot[half[h][i]] = i;
        for (int h = 0; h < 2; h++) for (int i = 0; i < n / 2; i++) for (int d = 0; d < 4; d++) {
            int x = half[h][i]; near[h][d][i] = slot[g.up[d][x]]; near[h][4 + d][i] = slot[g.down[d][x]];
            for (int j = 0; j < 18; j++) links[h][72 * i + 18 * d + j] = (float) u[TripleForce.at(x, d) + j];
        }
    }
    /** Three complex factors (a, A), (b, B), (c, C) times the three numbers at p, added to row o. */
    static void row(float[] f, int p, float[] o, int at, int R, float a, float A, float b, float B, float c, float C) {
        int q = p + R, r = q + R, s = r + R, t = s + R, w = t + R;
        for (int j = 0; j < R; j++) o[at + j] += a * f[p + j] - A * f[q + j] + b * f[r + j] - B * f[s + j] + c * f[t + j] - C * f[w + j];
        for (int j = 0; j < R; j++) o[at + R + j] += a * f[q + j] + A * f[p + j] + b * f[s + j] + B * f[r + j] + c * f[w + j] + C * f[t + j];
    }
    void hop(float[] f, float[] o, int which, int R) {
        float[] a = new float[6 * R], u = links[which], v = links[1 - which];
        for (int i = 0; i < n / 2; i++) {
            Arrays.fill(a, 0);
            for (int d = 0; d < 4; d++) {
                int p = near[which][d][i] * 6 * R, y = near[which][4 + d][i], q = y * 6 * R, k = 72 * i + 18 * d, l = 72 * y + 18 * d;
                for (int c = 0; c < 3; c++, k += 6, l += 2) {
                    row(f, p, a, 2 * c * R, R, u[k], u[k + 1], u[k + 2], u[k + 3], u[k + 4], u[k + 5]);
                    row(f, q, a, 2 * c * R, R, -v[l], v[l + 1], -v[l + 6], v[l + 7], -v[l + 12], v[l + 13]);
                }
            }
            System.arraycopy(a, 0, o, 6 * R * i, 6 * R);
        }
    }
    static double[] dots(float[] a, float[] b, int R) {
        double[] o = new double[R]; float[] w = new float[R];
        for (int i = 0; i < a.length; i += 6 * R) {
            Arrays.fill(w, 0); for (int c = i; c < i + 6 * R; c += R) for (int j = 0; j < R; j++) w[j] += a[c + j] * b[c + j];
            for (int j = 0; j < R; j++) o[j] += w[j];
        }
        return o;
    }
    static float[] small(double[] a) { float[] o = new float[a.length]; for (int i = 0; i < o.length; i++) o[i] = (float) a[i]; return o; }
    /** x = x + a y, and x = a y + b x, with a factor for each start. */
    static void more(float[] x, float[] a, float[] y) { int R = a.length; for (int i = 0; i < x.length; i += R) for (int j = 0; j < R; j++) x[i + j] += a[j] * y[i + j]; }
    static void mix(float[] x, float[] a, float[] y, float[] b) { int R = a.length; for (int i = 0; i < x.length; i += R) for (int j = 0; j < R; j++) x[i + j] = a[j] * y[i + j] + b[j] * x[i + j]; }

    /** The mean of objects() over the starts. */
    double[][][] together(double[] v, int[] from, int times, double[] mass, double small) {
        if (links == null) pack();
        int R = 3 * from.length, N = 3 * n * R, K = mass.length; float[] r = new float[N], t = new float[N], q = new float[N]; float[][] y = new float[K][N], p = new float[K][];
        for (int e = 0; e < from.length; e++) for (int c = 0; c < 3; c++) {
            double[] s = new double[F * n]; s[F * from[e] + 2 * c] = 1; s = spread(v, s, times, place(from[e])[3]);
            for (int i = 0; i < n / 2; i++) for (int j = 0; j < 6; j++) r[(6 * i + j) * R + 3 * e + c] = (float) s[F * half[0][i] + j];
        }
        double base = mass[0] * mass[0]; double[] rr = dots(r, r, R), goal = new double[R], a0 = new double[R], b0 = new double[R]; double[][] z = new double[K][R], old = new double[K][R]; boolean[] done = new boolean[K];
        for (int k = 0; k < K; k++) { p[k] = r.clone(); Arrays.fill(z[k], 1); Arrays.fill(old[k], 1); } Arrays.fill(a0, 1);
        for (int j = 0; j < R; j++) goal[j] = small * small * rr[j];
        for (steps = 0; !done[0]; steps++) {
            if (steps == 5000) throw new IllegalStateException("no answer in 5000 steps");
            hop(p[0], t, 1, R); hop(t, q, 0, R);
            float w = (float) base; for (int i = 0; i < N; i++) q[i] = w * p[0][i] - q[i];
            double[] pq = dots(p[0], q, R), a = new double[R]; double[][] next = new double[K][R];
            for (int j = 0; j < R; j++) a[j] = rr[j] / pq[j];
            for (int k = 0; k < K; k++) if (!done[k]) {
                double shift = mass[k] * mass[k] - base; double[] c = new double[R];
                for (int j = 0; j < R; j++) { next[k][j] = z[k][j] * old[k][j] * a0[j] / (a[j] * b0[j] * (old[k][j] - z[k][j]) + old[k][j] * a0[j] * (1 + shift * a[j])); c[j] = a[j] * next[k][j] / z[k][j]; }
                more(y[k], small(c), p[k]);
            }
            double[] minus = new double[R], b = new double[R]; for (int j = 0; j < R; j++) minus[j] = -a[j];
            more(r, small(minus), q); double[] now = dots(r, r, R);
            for (int j = 0; j < R; j++) b[j] = now[j] / rr[j];
            for (int k = 0; k < K; k++) if (!done[k]) {
                double[] c = new double[R]; boolean all = true;
                for (int j = 0; j < R; j++) { double e = next[k][j] / z[k][j]; c[j] = b[j] * e * e; all &= next[k][j] * next[k][j] * now[j] < goal[j]; }
                if (all) { done[k] = true; continue; }
                mix(p[k], small(next[k]), r, small(c)); old[k] = z[k]; z[k] = next[k];
            }
            rr = now; a0 = a; b0 = b;
        }
        double[][][] o = new double[K][KINDS][T]; double[] G = new double[18];
        for (int k = 0; k < K; k++) {
            hop(y[k], t, 1, R); float m = (float) mass[k];
            for (int e = 0; e < from.length; e++) {
                double[][] one = new double[KINDS][T]; int start = place(from[e])[3];
                for (int x = 0; x < n; x++) {
                    int[] at = place(x); boolean odd = (at[0] + at[1] + at[2] + at[3] & 1) == 1; float[] f = odd ? t : y[k]; float w = odd ? -1 : m;
                    for (int c = 0; c < 3; c++) for (int j = 0; j < 6; j++) G[6 * c + j] = w * f[(6 * slot[x] + j) * R + 3 * e + c];
                    count(one, G, at, start);
                }
                fold(one); for (int j = 0; j < KINDS; j++) for (int i = 0; i < T; i++) o[k][j][i] += one[j][i] / from.length;
            }
        }
        return o;
    }
    /** What one node adds to the four objects. */
    void count(double[][] o, double[] G, int[] p, int start) {
        int t = (p[3] - start + T) % T, a = 1 - 2 * (p[0] & 1), b = 1 - 2 * (p[1] & 1), c = 1 - 2 * (p[2] & 1); double size = 0; for (double w : G) size += w * w;
        o[0][t] += size; o[1][t] += size * (a + b + c) / 3; o[2][t] += size * (a * b + b * c + c * a) / 3;
        if (a + b + c == 3) for (int[] e : MovingEnds.EPS) {
            double A = G[2 * e[0]], B = G[2 * e[0] + 1], C = G[6 + 2 * e[1]], D = G[7 + 2 * e[1]], r = A * C - B * D, m = A * D + B * C;
            o[3][t] += (p[3] < start ? -1 : 1) * e[3] * (r * G[12 + 2 * e[2]] - m * G[13 + 2 * e[2]]);
        }
    }
    void fold(double[][] m) { for (int k = 0; k < KINDS; k++) { double[] f = m[k].clone(); for (int t = 1; t < T; t++) m[k][t] = (f[t] + (k == 3 ? (t % 2 == 0 ? -1 : 1) : 1) * f[T - t]) / 2; } }

    static void check() {
        double off = 0;                                                            // turning the spin node by node takes every g_m to a sign
        for (int p = 0; p < 16; p++) for (int d = 0; d < 4; d++) {
            double[][][] w = turn(p), z = turn(p ^ 1 << d), m = MovingEnds.by(MovingEnds.flip(w), MovingEnds.gamma(d), z); int sign = Integer.bitCount(p & (1 << d) - 1) % 2 == 0 ? 1 : -1;
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) off = Math.max(off, Math.hypot(m[i][j][0] - (i == j ? sign : 0), m[i][j][1]));
        }
        System.out.printf("turned node by node, the naive hop is a sign, the same for all four spin parts: off by %.1e%n", off);
        TripleForce flat = new TripleForce(4, 64, 5.7, 1); BareHop b = new BareHop(flat, flat.u); double m = 0.45, own = Math.log(m + Math.sqrt(m * m + 1)); double[][][] o = b.objects(flat.u, 0, 0, new double[]{m}, 1e-13);
        System.out.printf("flat links, m = 0.45: an end's own mass is arcsinh m = %.6f. Pairs and threes that do not pull:%n", own);
        for (int k = 0; k < KINDS; k++) { System.out.printf("  %-14s %.6f, at times 5, 8, 11, 14:", NAME[k], (k < 3 ? 2 : 3) * own); for (int s = 5; s < 15; s += 3) System.out.printf(" %.6f", Math.log(o[0][k][s] / o[0][k][s + 1])); System.out.println(); }

        TripleForce g = new TripleForce(4, 8, 5.7, 7); g.sweeps(30); b = new BareHop(g, g.u); SplittableRandom r = new SplittableRandom(3); double[] s = new double[F * g.sites], t = new double[F * g.sites];
        for (int x : b.half[0]) for (int i = 0; i < F; i++) s[F * x + i] = r.nextDouble() - 0.5;
        double[][] f = b.solve(s, MASS, 1e-11); off = 0;
        for (int k = 0; k < MASS.length; k++) { b.hop(f[k], t, 0); b.hop(f[k], t, 1); for (int i = 0; i < t.length; i++) off = Math.max(off, Math.abs(MASS[k] * f[k][i] + t[i] - s[i])); }
        System.out.printf("solving for all m at once and putting each back in: off by %.1e%n", off);
        TripleForce name = new TripleForce(4, 8, 0.5, 9); name.sweeps(3); double[] v = g.smooth(4); double[][][] first = b.objects(v, 0, 2, MASS, 1e-11), second = new BareHop(g, rename(g, name, g.u)).objects(rename(g, name, v), 0, 2, MASS, 1e-11);
        off = 0; for (int k = 0; k < MASS.length; k++) for (int j = 0; j < KINDS; j++) for (int i = 0; i < 8; i++) off = Math.max(off, Math.abs(first[k][j][i] - second[k][j][i]) / Math.abs(first[k][j][0]));
        System.out.printf("renaming every node changes none of the objects: off by %.1e of the value at time 0%n", off);
        TripleForce wide = new TripleForce(6, 16, 5.7, 8); wide.sweeps(30); v = wide.smooth(4); b = new BareHop(wide, wide.u); int[] from = {0, wide.at(new int[]{2, 4, 0, 6})};
        second = b.together(v, from, 2, MASS, 1e-6); double[][][] p = b.objects(v, 0, 2, MASS, 1e-11), q = b.objects(v, from[1], 2, MASS, 1e-11); double[] far = new double[KINDS];
        for (int k = 0; k < MASS.length; k++) for (int j = 0; j < KINDS; j++) for (int i = 0; i < 8; i++) { double e = (p[k][j][i] + q[k][j][i]) / 2; far[j] = Math.max(far[j], Math.abs(second[k][j][i] / e - 1)); }
        System.out.printf("many starts at once in single precision against one at a time in double, largest relative change: pion %.1e, rho %.1e, 2nd form %.1e, proton %.1e%n", far[0], far[1], far[2], far[3]);
        double[] c = new double[24], err = new double[24]; for (int i = 0; i < 24; i++) { c[i] = 3 * wave(0.7, i, 24, true) - (i % 2 == 0 ? 1 : -1) * 1.5 * wave(1.1, i, 24, true); err[i] = 0.01 * wave(0.7, i, 24, true); }
        double[] two = fit(c, err, 4, 10, true); System.out.printf("the fit finds masses 0.7 and 1.1 put in by hand: %.4f %.4f%n", two[0], two[1]);
    }
    static double[][][] turn(int p) { double[][][] o = new double[4][4][2]; for (int i = 0; i < 4; i++) o[i][i][0] = 1; for (int d = 0; d < 4; d++) if ((p >> d & 1) == 1) o = MovingEnds.by(o, MovingEnds.gamma(d)); return o; }
    static double[] rename(TripleForce g, TripleForce name, double[] v) {
        double[] o = v.clone(), t = new double[18];
        for (int s = 0; s < g.sites; s++) for (int d = 0; d < 4; d++) { System.arraycopy(name.u, TripleForce.at(s, 0), t, 0, 18); TripleForce.mul(t, v, TripleForce.at(s, d), false); TripleForce.mul(t, name.u, TripleForce.at(g.up[d][s], 0), true); System.arraycopy(t, 0, o, TripleForce.at(s, d), 18); }
        return o;
    }

    // ---- Masses.

    static double wave(double m, int t, int T, boolean both) { return MovingEnds.wave(m, t, T, both); }
    /** Two masses, the second with a sign that alternates in time. For each two masses the sizes are solved for. {mass, second mass, miss} */
    static double[] fit(double[] c, double[] err, int from, int to, boolean both) {
        double best = Double.MAX_VALUE, m = 0, k = 0;
        for (double a = 0.15; a < 2.6; a += 0.1) for (double b = 0.15; b < 3.1; b += 0.15) { double e = miss(a, b, c, err, from, to, both); if (e < best) { best = e; m = a; k = b; } }
        for (double w = 0.08; w > 1e-6; ) {
            boolean moved = false;
            for (int i = -1; i <= 1; i++) for (int j = -1; j <= 1; j++) { double a = m + i * w, b = k + j * w; if (a < 0.05 || b < 0.05 || b > 4) continue; double e = miss(a, b, c, err, from, to, both); if (e < best) { best = e; m = a; k = b; moved = true; } }
            if (!moved) w /= 2;
        }
        return new double[]{m, k, best};
    }
    static double miss(double m, double k, double[] c, double[] err, int from, int to, boolean both) {
        double aa = 0, ab = 0, bb = 0, ac = 0, bc = 0, cc = 0;
        for (int t = from; t <= to; t++) { double a = wave(m, t, c.length, both) / err[t], b = (t % 2 == 0 ? 1 : -1) * wave(k, t, c.length, both) / err[t], y = c[t] / err[t]; aa += a * a; ab += a * b; bb += b * b; ac += a * y; bc += b * y; cc += y * y; }
        double det = aa * bb - ab * ab; if (det < 1e-13 * aa * bb) return Double.MAX_VALUE; double p = (ac * bb - bc * ab) / det, q = (bc * aa - ac * ab) / det; return cc - p * ac - q * bc;
    }
    interface Of { double[] of(double[][][] m); }
    static double[][][] mean(List<double[][][]> d, int without) {
        int T = d.get(0)[0][0].length, k = d.size() - (without < 0 ? 0 : 1); double[][][] o = new double[MASS.length][KINDS][T];
        for (int c = 0; c < d.size(); c++) if (c != without) for (int m = 0; m < MASS.length; m++) for (int j = 0; j < KINDS; j++) for (int t = 0; t < T; t++) o[m][j][t] += d.get(c)[m][j][t] / k;
        return o;
    }
    static double[][] jack(List<double[][][]> d, Of f) {
        double[] v = f.of(mean(d, -1)), e = new double[v.length];
        for (int c = 0; c < d.size(); c++) { double[] w = f.of(mean(d, c)); for (int i = 0; i < e.length; i++) e[i] += (w[i] - v[i]) * (w[i] - v[i]); }
        for (int i = 0; i < e.length; i++) e[i] = Math.sqrt(e[i] * (d.size() - 1) / d.size());
        return new double[][]{v, e};
    }
    static void masses(List<double[][][]> d, double b, int sets) {
        int T = d.get(0)[0][0].length, K = MASS.length; boolean fine = T > 30; double[][][] err = new double[K][KINDS][];
        for (int m = 0; m < K; m++) for (int j = 0; j < KINDS; j++) { int a = m, c = j; err[m][j] = jack(d, w -> w[a][c])[1]; }
        System.out.printf("%nb = %.2f, %d steps of time, %d sets of links in %d chains.%n", b, T, sets, CHAINS);
        int[][] windows = fine ? new int[][]{{6, 14}, {5, 14}, {8, 16}} : new int[][]{{4, 10}, {3, 10}, {5, 11}};
        for (int w = 0; w < windows.length; w++) {
            int from = windows[w][0], to = windows[w][1];
            Of all = o -> {
                double[] r = new double[K * 8];
                for (int m = 0; m < K; m++) {
                    r[8 * m] = MovingEnds.fit(o[m][0], err[m][0], fine ? 9 : 6, fine ? 16 : 11, true);
                    for (int j = 1; j < KINDS; j++) { double[] f = fit(o[m][j], err[m][j], from, to, j < 3); r[8 * m + j] = f[0]; if (j == 1) r[8 * m + 6] = f[2]; if (j == 3) r[8 * m + 7] = f[2]; }
                    r[8 * m + 4] = r[8 * m] / r[8 * m + 1]; r[8 * m + 5] = r[8 * m + 3] / r[8 * m + 1];
                }
                return r; };
            double[][] v = jack(d, all);
            System.out.printf("%n%s, times %d to %d. Masses per step.%n   m       pion               rho                rho, 2nd form      proton             pion/rho           proton/rho         misfit rho, proton%n", w == 0 ? "Main" : "Check", from, to);
            for (int m = 0; m < K; m++) { StringBuilder s = new StringBuilder(String.format("   %.2f ", MASS[m])); for (int j = 0; j < 6; j++) s.append(String.format("   %-16s", MovingEnds.pm(v[0][8 * m + j], v[1][8 * m + j], 4))); System.out.println(s + String.format("   %.1f, %.1f", v[0][8 * m + 6], v[0][8 * m + 7])); }
            if (w > 0) continue;
            double[][] z = jack(d, o -> {
                double[] r = all.of(o), out = new double[4], y = new double[3], e = new double[3], x = Arrays.copyOf(MASS, 3);
                for (int m = 0; m < 3; m++) { y[m] = r[8 * m] * r[8 * m]; e[m] = 2 * r[8 * m] * v[1][8 * m]; } out[0] = MovingEnds.straight(x, y, e)[0];
                for (int j = 1; j < 3; j++) { int i = j == 1 ? 1 : 3; for (int m = 0; m < 3; m++) { y[m] = r[8 * m + i]; e[m] = v[1][8 * m + i]; } out[j] = MovingEnds.straight(x, y, e)[0]; }
                out[3] = out[2] / out[1]; return out; });
            System.out.printf("   m = 0 from a straight line through the three lightest: pion squared %s, rho %s, proton %s, proton/rho %s%n", MovingEnds.pm(z[0][0], z[1][0], 4), MovingEnds.pm(z[0][1], z[1][1], 3), MovingEnds.pm(z[0][2], z[1][2], 3), MovingEnds.pm(z[0][3], z[1][3], 3));
        }
    }
    static Path data(double b) { return Path.of(String.format("bare-hop-%.2f-data.txt", b)); }
    static List<double[][][]> read(double b) throws Exception {
        List<String> l = Files.readAllLines(data(b)); List<double[][][]> d = new ArrayList<>();
        for (int at = 1; at < l.size(); ) { double[][][] o = new double[MASS.length][KINDS][]; for (double[][] a : o) for (int j = 0; j < KINDS; j++) a[j] = Arrays.stream(l.get(at++).split(" ")).skip(3).mapToDouble(Double::parseDouble).toArray(); d.add(o); }
        return d;
    }
    public static void main(String[] args) throws Exception {
        if (args[0].equals("read")) { double b = Double.parseDouble(args[1]); masses(read(b), b, CHAINS * (b > 5.8 ? 4 : 12)); return; }
        check(); if (args[0].equals("check")) return;
        if (args[0].equals("time")) {
            TripleForce g = new TripleForce(12, 24, 5.7, 3); g.sweeps(25); double[] v = g.smooth(10); BareHop h = new BareHop(g, g.u);
            int[] from = {0, g.at(new int[]{6, 0, 6, 6}), g.at(new int[]{0, 6, 6, 12}), g.at(new int[]{6, 6, 0, 18})};
            IntStream.range(0, 32).parallel().forEach(i -> { long t = System.nanoTime(); BareHop m = new BareHop(g, g.u); m.together(v, from, SPREADS, MASS, 1e-6); System.out.printf("a set of links, four starts, all threads busy: %.1f s, %d steps%n", (System.nanoTime() - t) / 1e9, m.steps); });
            return;
        }
        double b = Double.parseDouble(args[0]); boolean fine = b > 5.8; int space = fine ? 18 : 12, time = 2 * space, each = fine ? 4 : 12; long start = System.nanoTime();
        List<double[][][]> d = IntStream.range(0, CHAINS).parallel().mapToObj(c -> {
            TripleForce g = new TripleForce(space, time, b, (long) (b * 100) * 1000 + c); g.sweeps(100); double[][][] sum = new double[MASS.length][KINDS][time];
            for (int i = 0; i < each; i++) {
                g.sweeps(REST); double[] v = g.smooth(10); BareHop h = new BareHop(g, g.u); h.pack(); h.u = null; int far = space / 4 * 2;
                int[] from = new int[4]; for (int k = 0; k < 4; k++) from[k] = g.at(new int[]{k % 2 * far, k / 2 * far, (k + 1) / 2 % 2 * far, k * (time / 4 / 2 * 2)});     // four starts, far apart
                for (int two = 0; two < 4; two += 2) {                             // two at a time, to keep memory small
                    double[][][] o = h.together(v, new int[]{from[two], from[two + 1]}, SPREADS, MASS, 1e-6);
                    for (int m = 0; m < MASS.length; m++) for (int j = 0; j < KINDS; j++) for (int t = 0; t < time; t++) sum[m][j][t] += o[m][j][t] / each / 2;
                }
                System.err.printf("chain %d, %d of %d, %.0f s%n", c, i + 1, each, (System.nanoTime() - start) / 1e9);
            }
            return sum; }).toList();
        List<String> l = new ArrayList<>(); l.add("# chain, m, object (0 pion, 1 rho, 2 rho 2nd form, 3 proton), then the values at each time");
        for (int c = 0; c < CHAINS; c++) for (int m = 0; m < MASS.length; m++) for (int j = 0; j < KINDS; j++) { StringBuilder s = new StringBuilder(c + " " + MASS[m] + " " + j); for (double x : d.get(c)[m][j]) s.append(String.format(" %.6e", x)); l.add(s.toString()); }
        Files.write(data(b), l); masses(d, b, CHAINS * each);
    }
}
