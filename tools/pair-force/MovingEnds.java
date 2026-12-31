import java.nio.file.*;
import java.util.*;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.IntStream;

/**
 * The ends move. Each has four spin parts and hops from node to node, turned by the links of TripleForce. Measured: the mass of an end with its opposite, and of three ends.
 * Run (about 30 minutes, 16 threads): java -Xmx6g -Djava.util.concurrent.ForkJoinPool.common.parallelism=15 MovingEnds.java > moving-ends-results.txt
 * Checks only: java MovingEnds.java check. One set of links, timed: java MovingEnds.java time. Masses again from moving-ends-data.txt, without new links: java MovingEnds.java read
 *
 * The hop is the Wilson operator of AlgebraicPhysics/Doublers.lean, which gives one kind of particle and lifts the 15 copies:
 *   D f(x) = f(x) - h x sum over the 4 directions of [(1 - g_m) U f(x + m) + (1 + g_m) U* f(x - m)].
 * h, how readily an end hops, is the only new number. The heavier the end, the smaller h; the end's own mass is (1/h - 1/h0)/2, with h0 where the lightest pair has no mass.
 * The ends feel the links; the links do not feel the ends (the "quenched" approximation: no new pairs appear).
 *
 * Grid 12^3 x 24 at b = 5.7, where a step is 0.180 fm (sqrt(K) = 0.402 per step from triple-results.txt, set to 440 MeV). So the box is 2.2 fm wide.
 * Four objects: a pair with opposite spins (pion), a pair with spins along each other (rho), three ends with one spin opposite (proton), three with all spins along each other (delta).
 *
 * Fixed before the first run: masses per step from one falling exponential, steps 6 to 11 in time for pairs and 5 to 9 for three, spread-out start and one-node finish.
 * Error: leaving out one chain at a time. In h: pair mass squared a straight line in 1/h, the other three masses straight lines in 1/h.
 *
 * Expected, written before the first run, from memory of published work without new pairs (Butler and others, GF11):
 *  1. h = 0.1650: pion 0.46, rho 0.65, proton 1.0. h = 0.1600: pion 0.69, rho 0.80, proton 1.3. h0 = 0.1694
 *  2. The mass of three does not go to zero with the ends' own mass. There: proton/rho about 1.4 at this coarse step (nature 1.22), proton about 800 to 850 MeV (nature 938).
 *  3. Delta above proton, rho above pion, more so the lighter the ends.
 * Against the setting: a proton mass that goes to zero with the ends' own mass, or more than 10% off the published numbers.
 */
public class MovingEnds {
    static final int M = 18, F = 24, SPACE = 12, TIME = 24, CHAINS = 16, EACH = 6, REST = 10, KINDS = 4;
    static final double B = 5.7, ROOT = 0.402, SPREAD = 0.25; static final int SPREADS = 10;
    static final double[] H = {0.1550, 0.1600, 0.1650};
    static final String[] NAME = {"pion", "rho", "proton", "delta"};
    static final int[] FROM = {6, 6, 5, 5}, TO = {11, 11, 9, 9};

    final TripleForce g; final double[] u; final int[][] half = new int[2][]; final int n;

    /** v: links. An end that goes once round in time comes back as minus itself. */
    MovingEnds(TripleForce g, double[] v) {
        this.g = g; u = v.clone(); n = g.sites; int[] c = new int[2]; half[0] = new int[n / 2]; half[1] = new int[n / 2];
        int a = g.size[0], T = g.size[3];
        for (int s = 0; s < n; s++) {
            int odd = (s % a + s / a % a + s / a / a % a + s / a / a / a) & 1; half[odd][c[odd]++] = s;
            if (s / a / a / a == T - 1) for (int i = 0; i < M; i++) u[TripleForce.at(s, 3) + i] *= -1;
        }
    }

    // ---- The hop. Spin parts 0, 1 (upper) and 2, 3 (lower); g_4 = diag(1, 1, -1, -1), g_i = [0, -i s_i; i s_i, 0].

    /** o = sum of hops of f, at the nodes of one half (even or odd); hops change the half. */
    void hop(double[] f, double[] o, int which) {
        double[] h = new double[12], w = new double[12], a = new double[F];
        for (int x : half[which]) {
            Arrays.fill(a, 0);
            for (int d = 0; d < 3; d++) {
                side(f, F * g.up[d][x], d, 1, h); link(u, TripleForce.at(x, d), h, w); back(a, w, d, 1);
                int y = g.down[d][x];
                side(f, F * y, d, -1, h); linkBack(u, TripleForce.at(y, d), h, w); back(a, w, d, -1);
            }
            int p = F * g.up[3][x], y = g.down[3][x], q = F * y;
            for (int i = 0; i < 12; i++) h[i] = 2 * f[p + 12 + i];
            link(u, TripleForce.at(x, 3), h, w); for (int i = 0; i < 12; i++) a[12 + i] += w[i];
            for (int i = 0; i < 12; i++) h[i] = 2 * f[q + i];
            linkBack(u, TripleForce.at(y, 3), h, w); for (int i = 0; i < 12; i++) a[i] += w[i];
            System.arraycopy(a, 0, o, F * x, F);
        }
    }
    /** h = upper + s (i s_d) lower: the half of (1 - s g_d) f that says it all. */
    static void side(double[] f, int k, int d, int s, double[] h) {
        int l = k + 12;
        for (int c = 0; c < 6; c += 2) {
            double a = f[l + c], A = f[l + c + 1], b = f[l + 6 + c], B = f[l + 7 + c], p, P, q, Q;
            if (d == 0) { p = -B; P = b; q = -A; Q = a; } else if (d == 1) { p = b; P = B; q = -a; Q = -A; } else { p = -A; P = a; q = B; Q = -b; }
            h[c] = f[k + c] + s * p; h[c + 1] = f[k + c + 1] + s * P; h[c + 6] = f[k + 6 + c] + s * q; h[c + 7] = f[k + 7 + c] + s * Q;
        }
    }
    /** The full (1 - s g_d) from its half: upper = w, lower = -s (i s_d) w. */
    static void back(double[] o, double[] w, int d, int s) {
        for (int c = 0; c < 6; c += 2) {
            double a = w[c], A = w[c + 1], b = w[6 + c], B = w[7 + c], p, P, q, Q;
            if (d == 0) { p = -B; P = b; q = -A; Q = a; } else if (d == 1) { p = b; P = B; q = -a; Q = -A; } else { p = -A; P = a; q = B; Q = -b; }
            o[c] += a; o[c + 1] += A; o[c + 6] += b; o[c + 7] += B;
            o[12 + c] -= s * p; o[13 + c] -= s * P; o[18 + c] -= s * q; o[19 + c] -= s * Q;
        }
    }
    static void link(double[] u, int k, double[] h, double[] w) {
        for (int j = 0; j < 12; j += 6) for (int r = 0; r < 3; r++) {
            int p = k + 6 * r;
            w[j + 2 * r] = u[p] * h[j] - u[p + 1] * h[j + 1] + u[p + 2] * h[j + 2] - u[p + 3] * h[j + 3] + u[p + 4] * h[j + 4] - u[p + 5] * h[j + 5];
            w[j + 2 * r + 1] = u[p] * h[j + 1] + u[p + 1] * h[j] + u[p + 2] * h[j + 3] + u[p + 3] * h[j + 2] + u[p + 4] * h[j + 5] + u[p + 5] * h[j + 4];
        }
    }
    static void linkBack(double[] u, int k, double[] h, double[] w) {
        for (int j = 0; j < 12; j += 6) for (int r = 0; r < 3; r++) {
            int p = k + 2 * r;
            w[j + 2 * r] = u[p] * h[j] + u[p + 1] * h[j + 1] + u[p + 6] * h[j + 2] + u[p + 7] * h[j + 3] + u[p + 12] * h[j + 4] + u[p + 13] * h[j + 5];
            w[j + 2 * r + 1] = u[p] * h[j + 1] - u[p + 1] * h[j] + u[p + 6] * h[j + 3] - u[p + 7] * h[j + 2] + u[p + 12] * h[j + 5] - u[p + 13] * h[j + 4];
        }
    }
    /** D f in full. */
    double[] whole(double[] f, double h) {
        double[] o = new double[F * n]; hop(f, o, 0); hop(f, o, 1);
        for (int i = 0; i < o.length; i++) o[i] = f[i] - h * o[i];
        return o;
    }

    // ---- Solving D f = s. The odd nodes are taken out first; what is left lives on the even ones.

    int steps;
    void even(double[] f, double[] o, double[] t, double hh) {
        hop(f, t, 1); hop(t, o, 0);
        for (int x : half[0]) for (int i = F * x; i < F * x + F; i++) o[i] = f[i] - hh * o[i];
    }
    double[] dot(double[] a, double[] b) {
        double re = 0, im = 0;
        for (int x : half[0]) for (int i = F * x; i < F * x + F; i += 2) { re += a[i] * b[i] + a[i + 1] * b[i + 1]; im += a[i] * b[i + 1] - a[i + 1] * b[i]; }
        return new double[]{re, im};
    }
    static double[] over(double[] a, double[] b) { double k = b[0] * b[0] + b[1] * b[1]; return new double[]{(a[0] * b[0] + a[1] * b[1]) / k, (a[1] * b[0] - a[0] * b[1]) / k}; }
    static double[] times(double[] a, double[] b) { return new double[]{a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]}; }

    double[] solve(double[] s, double h, double small) {
        int N = F * n; double[] t = new double[N], r = new double[N], x = new double[N], p = new double[N], v = new double[N], w = new double[N], q;
        hop(s, r, 0);
        for (int y : half[0]) for (int i = F * y; i < F * y + F; i++) { r[i] = s[i] + h * r[i]; p[i] = r[i]; }
        q = r.clone(); double[] rho = dot(q, r); double goal = small * small * rho[0];
        for (steps = 0; steps < 3000; steps++) {
            if (goal == 0) break;
            even(p, v, t, h * h);
            double[] a = over(rho, dot(q, v));
            for (int y : half[0]) for (int i = F * y; i < F * y + F; i += 2) { r[i] -= a[0] * v[i] - a[1] * v[i + 1]; r[i + 1] -= a[0] * v[i + 1] + a[1] * v[i]; }
            even(r, w, t, h * h);
            double[] o = dot(w, r); double k = dot(w, w)[0]; o[0] /= k; o[1] /= k;
            double left = 0;
            for (int y : half[0]) for (int i = F * y; i < F * y + F; i += 2) {
                x[i] += a[0] * p[i] - a[1] * p[i + 1] + o[0] * r[i] - o[1] * r[i + 1]; x[i + 1] += a[0] * p[i + 1] + a[1] * p[i] + o[0] * r[i + 1] + o[1] * r[i];
                r[i] -= o[0] * w[i] - o[1] * w[i + 1]; r[i + 1] -= o[0] * w[i + 1] + o[1] * w[i]; left += r[i] * r[i] + r[i + 1] * r[i + 1];
            }
            if (left < goal) break;
            double[] next = dot(q, r), e = times(over(next, rho), over(a, o)); rho = next;
            for (int y : half[0]) for (int i = F * y; i < F * y + F; i += 2) {
                double c = p[i] - (o[0] * v[i] - o[1] * v[i + 1]), C = p[i + 1] - (o[0] * v[i + 1] + o[1] * v[i]);
                p[i] = r[i] + e[0] * c - e[1] * C; p[i + 1] = r[i + 1] + e[0] * C + e[1] * c;
            }
        }
        if (steps == 3000) throw new IllegalStateException("no answer in 3000 steps");
        hop(x, t, 1);
        for (int y : half[1]) for (int i = F * y; i < F * y + F; i++) x[i] = s[i] + h * t[i];
        return x;
    }

    /** Spread f over the nodes near by, at each time by itself, along the smoothed links v. */
    static double[] spread(TripleForce g, double[] v, double[] f, int times, int only) {
        int space = g.sites / g.size[3], first = only < 0 ? 0 : only * space, last = only < 0 ? g.sites : first + space;
        double[] h = new double[12], w = new double[12]; double k = 1 / (1 + 6 * SPREAD);
        for (int i = 0; i < times; i++) {
            double[] o = new double[f.length];
            for (int x = first; x < last; x++) for (int l = 0; l < F; l += 12) {
                int at = F * x + l;
                for (int j = 0; j < 12; j++) o[at + j] = k * f[at + j];
                for (int d = 0; d < 3; d++) {
                    System.arraycopy(f, F * g.up[d][x] + l, h, 0, 12); link(v, TripleForce.at(x, d), h, w); for (int j = 0; j < 12; j++) o[at + j] += k * SPREAD * w[j];
                    int y = g.down[d][x];
                    System.arraycopy(f, F * y + l, h, 0, 12); linkBack(v, TripleForce.at(y, d), h, w); for (int j = 0; j < 12; j++) o[at + j] += k * SPREAD * w[j];
                }
            }
            f = o;
        }
        return f;
    }

    // ---- The four objects. S[start part][24 x node + end part].

    record Sparse(int[] row, int[] col, double[] re, double[] im) {}
    static double[][][] gamma(int d) {
        double[][][] m = new double[4][4][2];
        if (d == 3) { m[0][0][0] = m[1][1][0] = 1; m[2][2][0] = m[3][3][0] = -1; return m; }
        double[][][] s = new double[2][2][2];                                     // i times the Pauli matrix
        if (d == 0) s[0][1][1] = s[1][0][1] = 1; else if (d == 1) { s[0][1][0] = 1; s[1][0][0] = -1; } else { s[0][0][1] = 1; s[1][1][1] = -1; }
        for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) for (int c = 0; c < 2; c++) { m[i][2 + j][c] = -s[i][j][c]; m[2 + i][j][c] = s[i][j][c]; }
        return m;
    }
    static double[][][] by(double[][][]... all) {
        double[][][] o = all[0];
        for (int k = 1; k < all.length; k++) {
            double[][][] p = new double[4][4][2];
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int l = 0; l < 4; l++) { double[] z = times(o[i][l], all[k][l][j]); p[i][j][0] += z[0]; p[i][j][1] += z[1]; }
            o = p;
        }
        return o;
    }
    static double[][][] flip(double[][][] m) { double[][][] o = new double[4][4][2]; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { o[i][j][0] = m[j][i][0]; o[i][j][1] = -m[j][i][1]; } return o; }
    static Sparse sparse(double[][][] m) {
        int[] r = new int[4], c = new int[4]; double[] a = new double[4], b = new double[4]; int k = 0;
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (Math.hypot(m[i][j][0], m[i][j][1]) > 0.5) { r[k] = i; c[k] = j; a[k] = m[i][j][0]; b[k++] = m[i][j][1]; }
        if (k != 4) throw new IllegalStateException();
        return new Sparse(r, c, a, b);
    }
    static final double[][][] G5 = by(gamma(0), gamma(1), gamma(2), gamma(3)), CG5 = by(gamma(3), gamma(1), G5);
    static final Sparse IN = sparse(CG5), OUT = sparse(by(gamma(3), flip(CG5), gamma(3)));
    static final Sparse[] LEFT = new Sparse[3], RIGHT = new Sparse[3];
    static { for (int d = 0; d < 3; d++) { LEFT[d] = sparse(by(G5, gamma(d))); RIGHT[d] = sparse(by(gamma(d), G5)); } }
    static final int[][] EPS = {{0, 1, 2, 1}, {1, 2, 0, 1}, {2, 0, 1, 1}, {0, 2, 1, -1}, {2, 1, 0, -1}, {1, 0, 2, -1}};

    /** [object][time], from node 0 of time 0, forward and backward taken together. */
    static double[][] objects(TripleForce g, double[][] S) {
        int T = g.size[3], space = g.sites / T; double[][] sum = new double[2][T], three = new double[2][T], aligned = new double[2][T];
        double[] re = new double[144], im = new double[144];                      // [end spin][start spin][end colour][start colour]
        for (int x = 0; x < g.sites; x++) {
            int t = x / space;
            for (int j = 0; j < 12; j++) for (int i = 0; i < 12; i++) { int k = ((i / 3) * 4 + j / 3) * 9 + i % 3 * 3 + j % 3; re[k] = S[j][F * x + 2 * i]; im[k] = S[j][F * x + 2 * i + 1]; }
            for (int k = 0; k < 144; k++) sum[0][t] += re[k] * re[k] + im[k] * im[k];
            for (int d = 0; d < 3; d++) for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) {
                // trace of LEFT S RIGHT S*
                int p = (LEFT[d].col[a] * 4 + RIGHT[d].row[b]) * 9, q = (LEFT[d].row[a] * 4 + RIGHT[d].col[b]) * 9; double r = 0, m = 0;
                for (int c = 0; c < 9; c++) { r += re[p + c] * re[q + c] + im[p + c] * im[q + c]; m += im[p + c] * re[q + c] - re[p + c] * im[q + c]; }
                double A = LEFT[d].re[a], Ai = LEFT[d].im[a], C = RIGHT[d].re[b], Ci = RIGHT[d].im[b];
                sum[1][t] += (A * C - Ai * Ci) * r - (A * Ci + Ai * C) * m;
            }
            for (int s = 0; s < 4; s++) {
                three[s / 2][t] += proton(re, im, s);
                int k = s * 5 * 9;                                                // all three with the same spin part at both ends: a determinant
                for (int[] e : EPS) {
                    double a = re[k + e[0]], b = im[k + e[0]], c = re[k + 3 + e[1]], d = im[k + 3 + e[1]], r = a * c - b * d, m = a * d + b * c;
                    aligned[s / 2][t] += e[3] * (r * re[k + 6 + e[2]] - m * im[k + 6 + e[2]]);
                }
            }
        }
        return new double[][]{fold(sum[0], sum[0], 1), fold(sum[1], sum[1], 1), fold(three[0], three[1], 0), fold(aligned[0], aligned[1], 0)};
    }
    /** Forward f and backward b. sign 0: three ends change sign once round in time, and which sign their mirror image has is read off near the start. */
    static double[] fold(double[] f, double[] b, int sign) {
        int T = f.length; double[] o = new double[T]; double s = sign != 0 ? sign : Math.signum(f[2] * b[T - 2]), k = Math.signum(f[2]);
        for (int t = 0; t < T; t++) o[t] = k * (f[t] + s * b[(T - t) % T]) / 2;
        return o;
    }
    /** eps (first C g5 other) last, with both ways to match the two alike ends. s: spin part of the last. */
    static double proton(double[] re, double[] im, int s) {
        double all = 0;
        for (int i = 0; i < 4; i++) for (int o = 0; o < 4; o++) {
            int a = IN.row[i], b = IN.col[i], B = OUT.row[o], A = OUT.col[o]; double r = 0, m = 0;
            int D = (4 * b + B) * 9, U = (4 * a + A) * 9, V = (4 * s + s) * 9, X = (4 * a + s) * 9, Y = (4 * s + A) * 9;
            for (int[] e : EPS) for (int[] f : EPS) {
                int d = D + 3 * e[1] + f[1], p = U + 3 * e[0] + f[0], q = V + 3 * e[2] + f[2], x = X + 3 * e[0] + f[2], y = Y + 3 * e[2] + f[0], k = e[3] * f[3];
                double z = re[p] * re[q] - im[p] * im[q] - re[x] * re[y] + im[x] * im[y], w = re[p] * im[q] + im[p] * re[q] - re[x] * im[y] - im[x] * re[y];
                r += k * (re[d] * z - im[d] * w); m += k * (re[d] * w + im[d] * z);
            }
            double c = IN.re[i] * OUT.re[o] - IN.im[i] * OUT.im[o], C = IN.re[i] * OUT.im[o] + IN.im[i] * OUT.re[o];
            all += c * r - C * m;
        }
        return all;
    }
    /** All twelve starts at node 0, spread out. */
    static double[][] ends(MovingEnds m, double[] v, double h, int times, double small) {
        double[][] S = new double[12][];
        for (int j = 0; j < 12; j++) { double[] s = new double[F * m.n]; s[2 * j] = 1; S[j] = m.solve(spread(m.g, v, s, times, 0), h, small); }
        return S;
    }
    /** [h][finish: one node, spread][object][time] */
    static double[][][][] measure(TripleForce g, double[] v, double[] h) {
        MovingEnds m = new MovingEnds(g, g.u); double[][][][] o = new double[h.length][2][][];
        for (int i = 0; i < h.length; i++) {
            double[][] S = ends(m, v, h[i], SPREADS, 1e-8); o[i][0] = objects(g, S);
            for (int j = 0; j < 12; j++) S[j] = spread(g, v, S[j], SPREADS, -1);
            o[i][1] = objects(g, S);
        }
        return o;
    }

    // ---- Checks against things known exactly.

    static double largest(double[] a, double[] b) { double o = 0; for (int i = 0; i < a.length; i++) o = Math.max(o, Math.abs(a[i] - b[i])); return o; }
    static void check() {
        SplittableRandom r = new SplittableRandom(5);
        TripleForce flat = new TripleForce(4, 64, 5.7, 1); double[] f = new double[F * flat.sites], want; double off = 0, h = 0.11;
        MovingEnds m = new MovingEnds(flat, flat.u);
        for (int c = 0; c < 16; c++) {
            for (int x = 0; x < flat.sites; x++) { int[] at = {x % 4, x / 4 % 4, x / 16 % 4, x / 64}; int s = 0; for (int d = 0; d < 4; d++) s += (c >> d & 1) * at[d]; for (int i = 0; i < F; i++) f[F * x + i] = (s % 2 == 0 ? 1 : -1) * (i + 1); }
            double[] o = m.whole(f, h); double k = 1 - 8 * h + 4 * h * Integer.bitCount(c);
            for (int x = 64; x < flat.sites - 64; x++) for (int i = 0; i < F; i++) off = Math.max(off, Math.abs(o[F * x + i] - k * f[F * x + i]));
        }
        System.out.printf("flat links, the 16 fields of alternating sign: mass 1 - 8h + 4h x (directions that alternate), as in Doublers.lean: off by %.1e%n", off);
        double own = Math.log(1 + (1 / h - 8) / 2); double[][] o = objects(flat, ends(m, flat.u, h, 0, 1e-12));
        System.out.printf("flat links, h = 0.11: an end's own mass is ln(1 + (1/h - 8)/2) = %.5f. Pairs and threes that do not pull should have 2 and 3 of it:%n", own);
        for (int k = 0; k < KINDS; k++) { System.out.printf("  %-7s %.6f, at times 5, 8, 11, 14:", NAME[k], (k < 2 ? 2 : 3) * own); for (int s = 5; s < 15; s += 3) System.out.printf(" %.6f", k < 2 ? round(o[k], s) : Math.log(o[k][s] / o[k][s + 1])); System.out.println(); }

        TripleForce g = new TripleForce(4, 8, 5.7, 7); g.sweeps(30); m = new MovingEnds(g, g.u); int N = F * g.sites;
        double[] a = new double[N], b = new double[N]; for (int i = 0; i < N; i++) { a[i] = r.nextDouble() - 0.5; b[i] = r.nextDouble() - 0.5; }
        double[] left = all(a, five(m.whole(five(b), 0.16))), right = all(m.whole(a, 0.16), b);
        System.out.printf("g5 D g5 is D turned over: off by %.1e of %.1f%n", Math.hypot(left[0] - right[0], left[1] - right[1]), Math.hypot(left[0], left[1]));
        double[] x = m.solve(a, 0.16, 1e-10);
        System.out.printf("solving D f = s and putting f back in: off by %.1e%n", largest(m.whole(x, 0.16), a));

        TripleForce name = new TripleForce(4, 8, 0.5, 9); name.sweeps(3); double[] t = new double[M], old = g.u.clone();
        double[] v = g.smooth(4), V = v.clone(); double[][][][] first = measure(g, v, new double[]{0.15});
        for (int s = 0; s < g.sites; s++) for (int d = 0; d < 4; d++) {
            System.arraycopy(name.u, TripleForce.at(s, 0), t, 0, M);
            TripleForce.mul(t, old, TripleForce.at(s, d), false); TripleForce.mul(t, name.u, TripleForce.at(g.up[d][s], 0), true); System.arraycopy(t, 0, g.u, TripleForce.at(s, d), M);
            System.arraycopy(name.u, TripleForce.at(s, 0), t, 0, M);
            TripleForce.mul(t, v, TripleForce.at(s, d), false); TripleForce.mul(t, name.u, TripleForce.at(g.up[d][s], 0), true); System.arraycopy(t, 0, V, TripleForce.at(s, d), M);
        }
        for (int again = 0; again < 2; again++) {
            double[][][][] second = measure(g, again == 0 ? V : g.smooth(4), new double[]{0.15}); off = 0;
            for (int e = 0; e < 2; e++) for (int k = 0; k < KINDS; k++) for (int s = 0; s < 8; s++) off = Math.max(off, Math.abs(second[0][e][k][s] / first[0][e][k][s] - 1));
            System.out.printf(again == 0 ? "renaming every node changes none of the four objects: largest relative change %.1e%n" : "  the same, smoothing after renaming (each smoothed link is a near-best turn, found in 3 tries): %.1e%n", off);
        }
    }
    static double[] all(double[] a, double[] b) { double re = 0, im = 0; for (int i = 0; i < a.length; i += 2) { re += a[i] * b[i] + a[i + 1] * b[i + 1]; im += a[i] * b[i + 1] - a[i + 1] * b[i]; } return new double[]{re, im}; }
    static double[] five(double[] f) {
        double[] o = new double[f.length]; Sparse s = sparse(G5);
        for (int x = 0; x < f.length; x += F) for (int k = 0; k < 4; k++) for (int c = 0; c < 6; c += 2) {
            int i = x + 6 * s.row[k] + c, j = x + 6 * s.col[k] + c; o[i] += s.re[k] * f[j] - s.im[k] * f[j + 1]; o[i + 1] += s.re[k] * f[j + 1] + s.im[k] * f[j];
        }
        return o;
    }

    // ---- Masses.

    /** Mass at one time from c(t)/c(t+1), for a pair that goes both ways round. */
    static double round(double[] c, int t) {
        double want = c[t] / c[t + 1], lo = 1e-4, hi = 5; int T = c.length;
        for (int i = 0; i < 60; i++) { double m = (lo + hi) / 2; if (wave(m, t, T, true) / wave(m, t + 1, T, true) < want) lo = m; else hi = m; }
        return (lo + hi) / 2;
    }
    static double wave(double m, int t, int T, boolean both) { return Math.exp(-m * t) + (both ? Math.exp(-m * (T - t)) : 0); }
    /** One mass for the times from to to, each weighed by its error. */
    static double fit(double[] c, double[] err, int from, int to, boolean both) {
        double lo = 0.05, hi = 3;
        for (int i = 0; i < 80; i++) { double a = lo + (hi - lo) * 0.382, b = lo + (hi - lo) * 0.618; if (miss(a, c, err, from, to, both) < miss(b, c, err, from, to, both)) hi = b; else lo = a; }
        return (lo + hi) / 2;
    }
    static double miss(double m, double[] c, double[] err, int from, int to, boolean both) {
        double cc = 0, cw = 0, ww = 0;
        for (int t = from; t <= to; t++) { double w = wave(m, t, c.length, both) / err[t], y = c[t] / err[t]; cc += y * y; cw += y * w; ww += w * w; }
        return cc - cw * cw / ww;
    }
    interface Of { double[] of(double[][][][] m); }
    static double[][][][] mean(List<double[][][][]> d, int without) {
        double[][][][] o = new double[H.length][2][KINDS][TIME]; int k = d.size() - (without < 0 ? 0 : 1);
        for (int c = 0; c < d.size(); c++) if (c != without) for (int h = 0; h < H.length; h++) for (int e = 0; e < 2; e++) for (int j = 0; j < KINDS; j++) for (int t = 0; t < TIME; t++) o[h][e][j][t] += d.get(c)[h][e][j][t] / k;
        return o;
    }
    /** {values, errors} */
    static double[][] jack(List<double[][][][]> d, Of f) {
        double[] v = f.of(mean(d, -1)), e = new double[v.length];
        for (int c = 0; c < d.size(); c++) { double[] w = f.of(mean(d, c)); for (int i = 0; i < e.length; i++) e[i] += (w[i] - v[i]) * (w[i] - v[i]); }
        for (int i = 0; i < e.length; i++) e[i] = Math.sqrt(e[i] * (d.size() - 1) / d.size());
        return new double[][]{v, e};
    }
    static double[] straight(double[] x, double[] y, double[] err) {
        double n = 0, a = 0, b = 0, aa = 0, ab = 0;
        for (int i = 0; i < x.length; i++) { double w = 1 / (err[i] * err[i]); n += w; a += w * x[i]; b += w * y[i]; aa += w * x[i] * x[i]; ab += w * x[i] * y[i]; }
        double k = (n * ab - a * b) / (n * aa - a * a); return new double[]{(b - k * a) / n, k};
    }
    static String pm(double v, double e, int places) { return String.format("%." + places + "f +- %." + places + "f", v, e); }

    static void masses(List<double[][][][]> d) {
        double[][][][] err = new double[H.length][2][KINDS][];
        for (int h = 0; h < H.length; h++) for (int e = 0; e < 2; e++) for (int j = 0; j < KINDS; j++) { int a = h, b = e, c = j; err[h][e][j] = jack(d, m -> m[a][b][c])[1]; }
        System.out.printf("%nGrid %d^3 x %d, b = %.1f, %d sets of links in %d chains.%n", SPACE, TIME, B, CHAINS * EACH, CHAINS);
        System.out.println("\n1. Mass per step at each time t, from t to t + 1. Spread-out start, one-node finish.");
        for (int h = 0; h < H.length; h++) for (int j = 0; j < KINDS; j++) {
            StringBuilder s = new StringBuilder(String.format("h = %.4f %-7s", H[h], NAME[j])); int a = h, c = j;
            for (int t = 1; t <= (j < 2 ? 10 : 9); t++) { int at = t; double[][] v = jack(d, m -> new double[]{c < 2 ? round(m[a][0][c], at) : Math.log(m[a][0][c][at] / m[a][0][c][at + 1])}); s.append(String.format("  %.3f(%.0f)", v[0][0], 1000 * v[1][0])); }
            System.out.println(s);
        }
        for (int e = 0; e < 2; e++) {
            int end = e;
            Of one = m -> { double[] o = new double[H.length * KINDS]; for (int h = 0; h < H.length; h++) for (int j = 0; j < KINDS; j++) o[h * KINDS + j] = fit(m[h][end][j], err[h][end][j], FROM[j], TO[j], j < 2); return o; };
            double[][] v = jack(d, one);
            System.out.printf("%n%s Masses per step, %s finish%n   h        pion               rho                proton             delta              pion/rho           proton/rho%n", e == 0 ? "2." : "3. Check:", e == 0 ? "one-node" : "spread-out");
            for (int h = 0; h < H.length; h++) {
                StringBuilder s = new StringBuilder(String.format("   %.4f", H[h])); int k = h * KINDS;
                for (int j = 0; j < KINDS; j++) s.append(String.format("   %-16s", pm(v[0][k + j], v[1][k + j], 4)));
                double[][] q = jack(d, m -> { double[] o = one.of(m); return new double[]{o[k] / o[k + 1], o[k + 2] / o[k + 1]}; });
                System.out.println(s + "   " + pm(q[0][0], q[1][0], 3) + "    " + pm(q[0][1], q[1][1], 3));
            }
            double[] x = new double[H.length]; for (int h = 0; h < H.length; h++) x[h] = 1 / H[h];
            Of zero = m -> {
                double[] o = one.of(m), y = new double[H.length], w = new double[H.length], out = new double[7];
                for (int h = 0; h < H.length; h++) { y[h] = o[h * KINDS] * o[h * KINDS]; w[h] = 2 * o[h * KINDS] * v[1][h * KINDS]; }
                double[] p = straight(x, y, w); double at = -p[0] / p[1]; out[0] = 1 / at;
                for (int j = 1; j < KINDS; j++) { for (int h = 0; h < H.length; h++) { y[h] = o[h * KINDS + j]; w[h] = v[1][h * KINDS + j]; } double[] q = straight(x, y, w); out[j] = q[0] + q[1] * at; }
                out[4] = out[2] / out[1]; out[5] = out[2] / ROOT * 440; out[6] = out[1] / ROOT * 440; return out;
            };
            double[][] z = jack(d, zero);
            System.out.printf("   Ends without mass of their own: h0 = %s, rho %s, proton %s, delta %s, proton/rho %s%n", pm(z[0][0], z[1][0], 5), pm(z[0][1], z[1][1], 3), pm(z[0][2], z[1][2], 3), pm(z[0][3], z[1][3], 3), pm(z[0][4], z[1][4], 3));
            System.out.printf("   With sqrt(K) = 440 MeV: rho %.0f +- %.0f MeV, proton %.0f +- %.0f MeV, delta %.0f +- %.0f MeV%n", z[0][6], z[1][6], z[0][5], z[1][5], z[0][3] / ROOT * 440, z[1][3] / ROOT * 440);
            StringBuilder s = new StringBuilder("   An end's own mass, (1/h - 1/h0)/2:"); for (double h : H) s.append(String.format("  %.3f at h = %.4f", (1 / h - 1 / z[0][0]) / 2, h)); System.out.println(s);
        }
    }

    static final Path DATA = Path.of("moving-ends-data.txt");
    static void write(List<double[][][][]> d) throws Exception {
        List<String> o = new ArrayList<>(); o.add("# chain, h, finish (0 one node, 1 spread), object, then the values at times 0 to " + (TIME - 1));
        for (int c = 0; c < d.size(); c++) for (int h = 0; h < H.length; h++) for (int e = 0; e < 2; e++) for (int j = 0; j < KINDS; j++) {
            StringBuilder s = new StringBuilder(c + " " + H[h] + " " + e + " " + NAME[j]); for (double v : d.get(c)[h][e][j]) s.append(String.format(" %.6e", v)); o.add(s.toString());
        }
        Files.write(DATA, o);
    }
    static List<double[][][][]> read() throws Exception {
        List<String> l = Files.readAllLines(DATA); List<double[][][][]> d = new ArrayList<>(); int at = 1;
        while (at < l.size()) { double[][][][] o = new double[H.length][2][KINDS][TIME]; for (double[][][] a : o) for (double[][] b : a) for (double[] c : b) { String[] w = l.get(at++).split(" "); for (int t = 0; t < TIME; t++) c[t] = Double.parseDouble(w[4 + t]); } d.add(o); }
        return d;
    }
    public static void main(String[] args) throws Exception {
        String how = args.length > 0 ? args[0] : "";
        if (how.equals("read")) { masses(read()); return; }
        check();
        if (how.equals("check")) return;
        if (how.equals("time")) {
            TripleForce g = new TripleForce(SPACE, TIME, B, 3); long t = System.nanoTime(); g.sweeps(5); System.out.printf("a sweep: %.1f s%n", (System.nanoTime() - t) / 5e9);
            g.sweeps(20); t = System.nanoTime(); double[] v = g.smooth(10); System.out.printf("smoothing: %.1f s%n", (System.nanoTime() - t) / 1e9); MovingEnds m = new MovingEnds(g, g.u);
            for (double h : H) { t = System.nanoTime(); double[] s = new double[F * g.sites]; s[0] = 1; m.solve(spread(g, v, s, SPREADS, 0), h, 1e-8); System.out.printf("one start at h = %.4f: %.1f s, %d steps%n", h, (System.nanoTime() - t) / 1e9, m.steps); }
            return;
        }
        AtomicInteger done = new AtomicInteger(); long start = System.nanoTime();
        List<double[][][][]> d = IntStream.range(0, CHAINS).parallel().mapToObj(c -> {
            TripleForce g = new TripleForce(SPACE, TIME, B, 570_000 + c); g.sweeps(80); double[][][][] sum = new double[H.length][2][KINDS][TIME];
            for (int i = 0; i < EACH; i++) {
                g.sweeps(REST); double[][][][] o = measure(g, g.smooth(10), H);
                for (int h = 0; h < H.length; h++) for (int e = 0; e < 2; e++) for (int j = 0; j < KINDS; j++) for (int t = 0; t < TIME; t++) sum[h][e][j][t] += o[h][e][j][t] / EACH;
                System.err.printf("%d of %d, %.0f s%n", done.incrementAndGet(), CHAINS * EACH, (System.nanoTime() - start) / 1e9);
            }
            return sum; }).toList();
        write(d); masses(d);
    }
}
