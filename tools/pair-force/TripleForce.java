import java.util.*;
import java.util.function.Supplier;

/**
 * PairForce again with turns that act on triples: 3 x 3 complex, keeping sizes, determinant 1. This is the strong force without quarks.
 * Run: java -Xmx6g TripleForce.java > triple-results.txt
 *
 * One rule: links are as likely as exp(b x sum over unit squares of a third of the real part of the trace of the turn round the square). b is the only number put in.
 *
 * Expected, written before the first run, published values quoted from memory (SU(3) lattice gauge theory):
 *  1. a third of the trace of a unit square: 0.549, 0.568, 0.582 at b = 5.7, 5.8, 5.9
 *  2. sqrt(K) per step: 0.39, 0.32, 0.26 at the same b
 *  3. the pull lets go at b = 5.69 for a time of 4 steps, 5.80 for 5
 *  4. that temperature over sqrt(K): about 0.63, the same for both. With sqrt(K) = 440 MeV that is about 280 MeV
 */
public class TripleForce {
    static final int M = 18, FAR = 6, LONG = 5;                 // a matrix is 9 complex numbers, row by row
    static final int[][] PAIR = {{0, 1}, {0, 2}, {1, 2}};
    final int[] size; final int sites; final int[][] up, down; final double[] u; final SplittableRandom r; final double b;

    TripleForce(int space, int time, double b, long seed) {
        size = new int[]{space, space, space, time}; sites = space * space * space * time; this.b = b; r = new SplittableRandom(seed);
        up = new int[4][sites]; down = new int[4][sites]; u = new double[4 * M * sites];
        for (int s = 0; s < sites; s++) {
            int[] c = {s % space, s / space % space, s / space / space % space, s / space / space / space};
            for (int d = 0; d < 4; d++) {
                int keep = c[d];
                c[d] = (keep + 1) % size[d]; up[d][s] = at(c);
                c[d] = (keep + size[d] - 1) % size[d]; down[d][s] = at(c);
                c[d] = keep;
                for (int i = 0; i < 3; i++) u[at(s, d) + 8 * i] = 1;
            }
        }
    }
    int at(int[] c) { return ((c[3] * size[2] + c[2]) * size[1] + c[1]) * size[0] + c[0]; }
    static int at(int s, int d) { return (4 * s + d) * M; }
    static void one(double[] t) { Arrays.fill(t, 0); t[0] = t[8] = t[16] = 1; }

    /** o = o * v, or o * (v undone). */
    static void mul(double[] o, double[] v, int k, boolean back) {
        for (int i = 0; i < 18; i += 6) {
            double a = o[i], A = o[i + 1], c = o[i + 2], C = o[i + 3], e = o[i + 4], E = o[i + 5];
            for (int j = 0; j < 3; j++) {
                if (!back) {
                    int p = k + 2 * j, q = p + 6, s = p + 12;
                    o[i + 2 * j] = a * v[p] - A * v[p + 1] + c * v[q] - C * v[q + 1] + e * v[s] - E * v[s + 1];
                    o[i + 2 * j + 1] = a * v[p + 1] + A * v[p] + c * v[q + 1] + C * v[q] + e * v[s + 1] + E * v[s];
                } else {
                    int p = k + 6 * j;
                    o[i + 2 * j] = a * v[p] + A * v[p + 1] + c * v[p + 2] + C * v[p + 3] + e * v[p + 4] + E * v[p + 5];
                    o[i + 2 * j + 1] = A * v[p] - a * v[p + 1] + C * v[p + 2] - c * v[p + 3] + E * v[p + 4] - e * v[p + 5];
                }
            }
        }
    }
    static double trace(double[] t) { return (t[0] + t[8] + t[16]) / 3; }

    void around(double[] v, int s, int d, int dirs, double[] sum, double[] t) {
        Arrays.fill(sum, 0);
        int e = up[d][s];
        for (int n = 0; n < dirs; n++) if (n != d) {
            one(t); mul(t, v, at(e, n), false); mul(t, v, at(up[n][s], d), true); mul(t, v, at(s, n), true);
            for (int i = 0; i < M; i++) sum[i] += t[i];
            int f = down[n][s];
            one(t); mul(t, v, at(down[n][e], n), true); mul(t, v, at(f, d), true); mul(t, v, at(f, n), false);
            for (int i = 0; i < M; i++) sum[i] += t[i];
        }
    }

    /** The part of the product w that a turn of rows i and j can act on, as size and unit (a0 + i a.sigma). */
    static double part(double[] w, int i, int j, double[] q) {
        int ii = 8 * i, ij = 6 * i + 2 * j, ji = 6 * j + 2 * i, jj = 8 * j;
        q[0] = (w[ii] + w[jj]) / 2; q[1] = (w[ij + 1] + w[ji + 1]) / 2; q[2] = (w[ij] - w[ji]) / 2; q[3] = (w[ii + 1] - w[jj + 1]) / 2;
        double k = Math.sqrt(q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]);
        for (int n = 0; n < 4; n++) q[n] /= k;
        return k;
    }
    /** p = p * (q undone), for units a0 + i a.sigma. */
    static void undo(double[] p, double[] q) {
        double a = p[0], x = p[1], y = p[2], z = p[3], c = q[0], X = -q[1], Y = -q[2], Z = -q[3];
        p[0] = a * c - x * X - y * Y - z * Z;
        p[1] = a * X + c * x - (y * Z - z * Y); p[2] = a * Y + c * y - (z * X - x * Z); p[3] = a * Z + c * z - (x * Y - y * X);
    }
    /** Turn rows i and j of the matrix at k. */
    static void rows(double[] v, int k, int i, int j, double[] g) {
        int p = k + 6 * i, q = k + 6 * j;
        double a = g[0], x = g[1], y = g[2], z = g[3];
        for (int c = 0; c < 6; c += 2) {
            double e = v[p + c], E = v[p + c + 1], f = v[q + c], F = v[q + c + 1];
            v[p + c] = a * e - z * E + y * f - x * F; v[p + c + 1] = a * E + z * e + y * F + x * f;
            v[q + c] = -y * e - x * E + a * f + z * F; v[q + c + 1] = -y * E + x * e + a * F - z * f;
        }
    }
    static final int FRESH = 0, MIRROR = 1, BEST = 2;
    void turn(double[] v, int k, double[] sum, int how, double[] w, double[] q, double[] g) {
        System.arraycopy(v, k, w, 0, M);
        mul(w, sum, 0, false);
        for (int[] p : PAIR) {
            double size = part(w, p[0], p[1], q);
            if (how == FRESH) {
                double strong = 2 * b / 3 * size, a, x;
                do {
                    double c = Math.cos(2 * Math.PI * r.nextDouble());
                    x = -(Math.log(1 - r.nextDouble()) + c * c * Math.log(1 - r.nextDouble())) / strong;
                    a = r.nextDouble();
                } while (a * a > 1 - x / 2);
                double c = 1 - x, h = Math.sqrt(Math.max(0, 1 - c * c)), z = 2 * r.nextDouble() - 1, f = 2 * Math.PI * r.nextDouble(), l = Math.sqrt(1 - z * z);
                g[0] = c; g[1] = h * l * Math.cos(f); g[2] = h * l * Math.sin(f); g[3] = h * z;
            } else { g[0] = 1; g[1] = g[2] = g[3] = 0; if (how == MIRROR) undo(g, q); }
            undo(g, q);
            rows(v, k, p[0], p[1], g); rows(w, 0, p[0], p[1], g);
        }
    }
    void sweeps(int n) {
        double[] s = new double[M], t = new double[M], w = new double[M], q = new double[4], g = new double[4];
        for (int i = 0; i < n; i++) for (int how : new int[]{FRESH, MIRROR, MIRROR}) {
            for (int d = 0; d < 4; d++) for (int x = 0; x < sites; x++) {
                around(u, x, d, 4, s, t);
                turn(u, at(x, d), s, how, w, q, g);
                if (how == FRESH) clean(u, at(x, d));
            }
        }
    }
    /** Take rounding out: first two rows of size 1 and square to each other, the third from them. */
    static void clean(double[] v, int k) {
        double n = 0;
        for (int i = 0; i < 6; i++) n += v[k + i] * v[k + i];
        n = 1 / Math.sqrt(n);
        for (int i = 0; i < 6; i++) v[k + i] *= n;
        double re = 0, im = 0;
        for (int i = 0; i < 6; i += 2) { re += v[k + i] * v[k + 6 + i] + v[k + i + 1] * v[k + 7 + i]; im += v[k + i] * v[k + 7 + i] - v[k + i + 1] * v[k + 6 + i]; }
        n = 0;
        for (int i = 0; i < 6; i += 2) {
            v[k + 6 + i] -= re * v[k + i] - im * v[k + i + 1]; v[k + 7 + i] -= re * v[k + i + 1] + im * v[k + i];
            n += v[k + 6 + i] * v[k + 6 + i] + v[k + 7 + i] * v[k + 7 + i];
        }
        n = 1 / Math.sqrt(n);
        for (int i = 6; i < 12; i++) v[k + i] *= n;
        for (int c = 0; c < 3; c++) {
            int a = k + 2 * ((c + 1) % 3), e = k + 2 * ((c + 2) % 3), A = a + 6, E = e + 6;
            v[k + 12 + 2 * c] = v[a] * v[E] - v[a + 1] * v[E + 1] - v[e] * v[A] + v[e + 1] * v[A + 1];
            v[k + 13 + 2 * c] = -(v[a] * v[E + 1] + v[a + 1] * v[E] - v[e] * v[A + 1] - v[e + 1] * v[A]);
        }
    }
    double square() {
        double sum = 0; double[] t = new double[M];
        for (int s = 0; s < sites; s++) for (int d = 0; d < 4; d++) for (int e = 0; e < d; e++) {
            one(t); mul(t, u, at(s, d), false); mul(t, u, at(up[d][s], e), false); mul(t, u, at(up[e][s], d), true); mul(t, u, at(s, e), true);
            sum += trace(t);
        }
        return sum / 6 / sites;
    }
    double[] smooth(int times) {
        double[] v = u.clone(), s = new double[M], t = new double[M], w = new double[M], q = new double[4], g = new double[4];
        for (int n = 0; n < times; n++) {
            double[] next = v.clone();
            for (int x = 0; x < sites; x++) for (int d = 0; d < 3; d++) {
                around(v, x, d, 3, s, t);
                int k = at(x, d);
                for (int i = 0; i < M; i++) s[i] *= 0.5;
                one(t); mul(t, v, k, true);
                for (int i = 0; i < M; i++) s[i] += t[i];
                for (int i = 0; i < 3; i++) turn(next, k, s, BEST, w, q, g);
            }
            v = next;
        }
        return v;
    }
    double[][] loops() {
        double[] v = smooth(10), t = new double[M];
        double[][] sum = new double[FAR + 1][LONG + 1], side = new double[FAR + 1][M * sites], post = new double[LONG + 1][M * sites];
        run(v, 3, LONG, post);
        for (int d = 0; d < 3; d++) {
            run(v, d, FAR, side);
            for (int s = 0; s < sites; s++) for (int f = 1, x = s; f <= FAR; f++) {
                x = up[d][x];
                for (int l = 1, y = s; l <= LONG; l++) {
                    y = up[3][y];
                    System.arraycopy(side[f], M * s, t, 0, M);
                    mul(t, post[l], M * x, false); mul(t, side[f], M * y, true); mul(t, post[l], M * s, true);
                    sum[f][l] += trace(t) / 3 / sites;
                }
            }
        }
        return sum;
    }
    void run(double[] v, int d, int far, double[][] out) {
        double[] t = new double[M];
        for (int s = 0; s < sites; s++) {
            one(t);
            for (int f = 1, x = s; f <= far; f++) { mul(t, v, at(x, d), false); x = up[d][x]; System.arraycopy(t, 0, out[f], M * s, M); }
        }
    }
    double round() {
        double re = 0, im = 0; int space = sites / size[3]; double[] t = new double[M];
        for (int s = 0; s < space; s++) {
            one(t);
            for (int x = s, i = 0; i < size[3]; i++) { mul(t, u, at(x, 3), false); x = up[3][x]; }
            re += trace(t); im += (t[1] + t[9] + t[17]) / 3;
        }
        return Math.hypot(re, im) / space;
    }

    static double fit(double[][] w, int l) {
        double n = 0, x = 0, y = 0, xx = 0, xy = 0;
        for (int f = 2; f <= 5; f++) {
            double e = Math.log(w[f][l] / w[f][l + 1]) + Math.PI / 12 / f, g = 1.0 / (f * f);
            n += g; x += g * f; y += g * e; xx += g * f * f; xy += g * f * e;
        }
        return Math.sqrt(Math.max(0, (n * xy - x * y) / (n * xx - x * x)));
    }
    static final int CHAINS = 4, BINS = 3;
    /** One chain: its bins of loops, with the unit square kept in [0][0]. */
    static double[][][] chain(double b, int seed) {
        TripleForce g = new TripleForce(12, 12, b, (long) (b * 1000) * 10 + seed);
        g.sweeps(80);
        double[][][] w = new double[BINS][FAR + 1][LONG + 1];
        for (int i = 0; i < BINS; i++) for (int k = 0; k < 8; k++) {
            g.sweeps(2);
            double[][] l = g.loops(); l[0][0] = g.square();
            for (int f = 0; f <= FAR; f++) for (int t = 0; t <= LONG; t++) w[i][f][t] += l[f][t] / 8;
        }
        return w;
    }
    static double[][] mean(List<double[][]> w, int without) {
        double[][] m = new double[FAR + 1][LONG + 1];
        for (int i = 0; i < w.size(); i++) if (i != without) for (int f = 0; f <= FAR; f++) for (int t = 0; t <= LONG; t++) m[f][t] += w.get(i)[f][t] / (w.size() - (without < 0 ? 0 : 1));
        return m;
    }
    static double[] heat(int time, int space, double b, int n) {
        TripleForce g = new TripleForce(space, time, b, (long) (b * 1000) + time);
        g.sweeps(150);
        double a = 0, a2 = 0, a4 = 0;
        for (int i = 0; i < n; i++) { g.sweeps(1); double p = g.round(); a += p / n; a2 += p * p / n; a4 += p * p * p * p / n; }
        return new double[]{time, b, a, (a2 - a * a) * space * space * space, 1 - a4 / (2 * a2 * a2)};
    }

    public static void main(String[] args) {
        double[] cold = {5.7, 5.8, 5.9}, at4 = {5.60, 5.65, 5.67, 5.69, 5.71, 5.75, 5.80}, at5 = {5.70, 5.75, 5.78, 5.80, 5.82, 5.87};
        List<Supplier<Object>> jobs = new ArrayList<>();
        for (double b : cold) for (int c = 0; c < CHAINS; c++) { int seed = c; jobs.add(() -> chain(b, seed)); }
        for (double b : at4) jobs.add(() -> heat(4, 10, b, 700));
        for (double b : at5) jobs.add(() -> heat(5, 10, b, 700));
        List<Object> out = jobs.parallelStream().map(Supplier::get).toList();
        System.out.println("1 and 2. Grid 12^4. A third of the trace of a unit square; sqrt(K) from loops 2 to 3 and 3 to 4 steps long in time; energy of two charges 1 to 5 steps apart.");
        System.out.println("   b      square     sqrt(K), 2-3        sqrt(K), 3-4         energy");
        for (int i = 0; i < cold.length; i++) {
            List<double[][]> w = new ArrayList<>();
            for (int c = 0; c < CHAINS; c++) w.addAll(List.of((double[][][]) out.get(i * CHAINS + c)));
            double[][] m = mean(w, -1);
            StringBuilder s = new StringBuilder(String.format("   %.2f   %.4f", cold[i], m[0][0]));
            for (int l = 2; l <= 3; l++) {
                double all = fit(m, l), v = 0;
                for (int k = 0; k < w.size(); k++) { double one = fit(mean(w, k), l); v += (one - all) * (one - all); }
                s.append(String.format("     %.3f +- %.3f", all, Math.sqrt(v * (w.size() - 1) / w.size())));
            }
            s.append("    ");
            for (int f = 1; f <= 5; f++) s.append(String.format(" %.3f", Math.log(m[f][2] / m[f][3])));
            System.out.println(s);
        }
        System.out.println("\n3. Warm grids, 4 and 5 steps of time, 10^3 of space. Turn picked up once round in time: its size, how much it wavers, and a shape number (0 held, 0.5 free).");
        System.out.println("   time   b       size    wavers   shape");
        for (int i = cold.length * CHAINS; i < out.size(); i++) { double[] h = (double[]) out.get(i); System.out.printf("   %.0f      %.2f   %.4f   %6.2f   %.3f%n", h[0], h[1], h[2], h[3], h[4]); }
    }
}
