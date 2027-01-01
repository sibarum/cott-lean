import java.util.*;
import java.util.stream.*;

/**
 * The force made by turns on links that act on single numbers, on a grid of four directions. Nothing else is on the grid.
 * Run: java SingleForce.java check   (known answers, seconds)
 *      java SingleForce.java scan    (where the change is)
 *      java SingleForce.java lines   (the pull, with charges held for the whole time of the grid)
 *      java SingleForce.java run     (the ripple, and the pull from loops)
 *      java SingleForce.java ripple10 (the ripple against its known size, where turns are small)
 *
 * One rule, the same as in PairForce and TripleForce: a set of links is as likely as exp(b x sum over unit squares of the cosine of the turn round the square). Only what a turn acts on has changed.
 *
 * Expected, written before the first run, from memory of published work on this well studied system (compact U(1) lattice gauge theory):
 *  1. There is a sudden change at b = 1.011. Below it a pull that lasts, as for pairs and triples. Above it a pull that fades as 1/distance^2.
 *  2. Above: the pull at every distance is one number, a, times the pull of the field of a still charge on the same grid. With small turns a = 1/(4 pi b), and it is larger than that near the change, up to about 0.2.
 *  3. Above: the ripple has no mass, (2 sinh E/2)^2 = (2 sin p/2)^2, and it goes sideways only: two directions, both across its path, and nothing along it.
 *  4. Below: the ripple has a mass, and a third direction, along its path, as strong as the others.
 *  Added after the first check, before the main run: 'lines', because loops this short are slow to settle where the pull fades, and 'ripple10', because one reading of the ripple at b = 10 was 4 errors off. It was chance.
 *  Added after the main run: the part along the path at later times.
 *  What would sink guess E1: a lasting pull at every b that was run.
 */
public class SingleForce {
    final int L, T, V; final int[][] up, dn; final double[][] c, s; final SplittableRandom r; final double b;
    SingleForce(int L, int T, double b, long seed, boolean hot) {
        this.L = L; this.T = T; this.b = b; V = L * L * L * T; r = new SplittableRandom(seed); up = new int[4][V]; dn = new int[4][V]; c = new double[4][V]; s = new double[4][V];
        int[] n = {L, L, L, T}, step = {1, L, L * L, L * L * L};
        for (int d = 0; d < 4; d++) for (int x = 0; x < V; x++) {
            int k = x / step[d] % n[d]; up[d][x] = x + ((k + 1) % n[d] - k) * step[d]; dn[d][x] = x + ((k + n[d] - 1) % n[d] - k) * step[d];
            double a = hot ? r.nextDouble(2 * Math.PI) : 0; c[d][x] = Math.cos(a); s[d][x] = Math.sin(a);
        }
    }
    /** Sum over squares at a link of the other three sides, taken the same way as the link, over directions below dirs. */
    static void sides(double[][] c, double[][] s, int[][] up, int[][] dn, int d, int x, int dirs, double[] o) {
        double A = 0, B = 0; int e = up[d][x];
        for (int n = 0; n < dirs; n++) if (n != d) {
            int f = up[n][x]; // n(x) d(f) n(e)*
            double p = c[n][x] * c[d][f] - s[n][x] * s[d][f], q = c[n][x] * s[d][f] + s[n][x] * c[d][f];
            A += p * c[n][e] + q * s[n][e]; B += q * c[n][e] - p * s[n][e];
            int g = dn[n][x], h = dn[n][e]; // n(g)* d(g) n(h)
            p = c[n][g] * c[d][g] + s[n][g] * s[d][g]; q = c[n][g] * s[d][g] - s[n][g] * c[d][g];
            A += p * c[n][h] - q * s[n][h]; B += p * s[n][h] + q * c[n][h];
        }
        o[0] = A; o[1] = B;
    }
    void sweep(boolean flip) {
        double[] o = new double[2];
        for (int d = 0; d < 4; d++) for (int x = 0; x < V; x++) {
            sides(c, s, up, dn, d, x, 4, o); double m = Math.hypot(o[0], o[1]); if (m < 1e-12) continue;
            double a = o[0] / m, e = o[1] / m;
            if (flip) { // the mirror image about the best turn: equally likely
                double p = a * a - e * e, q = 2 * a * e, C = c[d][x], S = s[d][x]; double C2 = p * C + q * S, S2 = q * C - p * S, n = 1 / Math.hypot(C2, S2); c[d][x] = C2 * n; s[d][x] = S2 * n;
            } else { // a fresh turn with odds exp(k cos), by Best and Fisher
                double k = b * m, tau = 1 + Math.sqrt(1 + 4 * k * k), rho = (tau - Math.sqrt(2 * tau)) / (2 * k), R = (1 + rho * rho) / (2 * rho), w;
                while (true) { double z = Math.cos(Math.PI * r.nextDouble()); w = (1 + R * z) / (R + z); double h = k * (R - w), u = 1 - r.nextDouble(); if (h * (2 - h) > u || Math.log(h / u) + 1 >= h) break; }
                w = Math.max(-1, Math.min(1, w)); double v = Math.sqrt(1 - w * w); if (r.nextBoolean()) v = -v; c[d][x] = a * w - e * v; s[d][x] = a * v + e * w;
            }
        }
    }
    double square() { double t = 0; double[] o = new double[2]; for (int d = 0; d < 4; d++) for (int x = 0; x < V; x++) { sides(c, s, up, dn, d, x, 4, o); t += c[d][x] * o[0] + s[d][x] * o[1]; } return t / (24.0 * V); }
    void rename() { for (int x = 0; x < V; x++) { double a = r.nextDouble(2 * Math.PI), C = Math.cos(a), S = Math.sin(a); for (int d = 0; d < 4; d++) { turn(d, x, C, S); turn(d, dn[d][x], C, -S); } } }
    void turn(int d, int x, double C, double S) { double p = c[d][x] * C - s[d][x] * S; s[d][x] = c[d][x] * S + s[d][x] * C; c[d][x] = p; }

    static final int RM = 5, TM = 5;
    /** Loops R by T, with the space sides smoothed in space. */
    double[][] loops(int smooth) {
        double[][] C = new double[4][], S = new double[4][]; for (int d = 0; d < 4; d++) { C[d] = c[d].clone(); S[d] = s[d].clone(); }
        double[] o = new double[2];
        for (int k = 0; k < smooth; k++) { double[][] C2 = {new double[V], new double[V], new double[V], C[3]}, S2 = {new double[V], new double[V], new double[V], S[3]};
            for (int d = 0; d < 3; d++) for (int x = 0; x < V; x++) { sides(C, S, up, dn, d, x, 3, o); double p = C[d][x] + 0.5 * o[0], q = S[d][x] + 0.5 * o[1], n = 1 / Math.hypot(p, q); C2[d][x] = p * n; S2[d][x] = q * n; }
            C = C2; S = S2; }
        double[][] tc = new double[TM + 1][V], ts = new double[TM + 1][V], W = new double[RM + 1][TM + 1]; Arrays.fill(tc[0], 1);
        int[] at = IntStream.range(0, V).toArray(); int[][] later = new int[TM + 1][]; later[0] = at;
        for (int t = 1; t <= TM; t++) { later[t] = new int[V]; for (int x = 0; x < V; x++) { int y = later[t - 1][x]; later[t][x] = up[3][y]; tc[t][x] = tc[t - 1][x] * C[3][y] - ts[t - 1][x] * S[3][y]; ts[t][x] = tc[t - 1][x] * S[3][y] + ts[t - 1][x] * C[3][y]; } }
        for (int d = 0; d < 3; d++) { double[] lc = new double[V], ls = new double[V]; Arrays.fill(lc, 1); int[] e = at.clone();
            for (int R = 1; R <= RM; R++) { for (int x = 0; x < V; x++) { int y = e[x]; double p = lc[x] * C[d][y] - ls[x] * S[d][y]; ls[x] = lc[x] * S[d][y] + ls[x] * C[d][y]; lc[x] = p; e[x] = up[d][y]; }
                for (int t = 1; t <= TM; t++) { double sum = 0; int[] l = later[t]; for (int x = 0; x < V; x++) { int y = l[x], f = e[x];
                    double p = lc[x] * tc[t][f] - ls[x] * ts[t][f], q = lc[x] * ts[t][f] + ls[x] * tc[t][f], u = tc[t][x] * lc[y] - ts[t][x] * ls[y], v = tc[t][x] * ls[y] + ts[t][x] * lc[y]; sum += p * u + q * v; }
                    W[R][t] += sum / (3.0 * V); } } }
        return W;
    }
    /** The ripple: sine of the turn round squares in space, as a wave with n waves across the grid. [n-1][0 along, 1 across, 2 one across with the other][t] */
    double[][][] ripple() {
        double[][][] out = new double[2][3][T / 2 + 1]; int S3 = L * L * L;
        for (int n = 1; n <= 2; n++) for (int k = 0; k < 3; k++) { // k: the way it goes
            double[][][] w = new double[3][T][2];
            for (int f = 0; f < 3; f++) { int i = (f + 1) % 3, j = (f + 2) % 3; for (int x = 0; x < V; x++) {
                int a = up[i][x], g = up[j][x]; double p = c[i][x] * c[j][a] - s[i][x] * s[j][a], q = c[i][x] * s[j][a] + s[i][x] * c[j][a], u = p * c[i][g] + q * s[i][g], v = q * c[i][g] - p * s[i][g], sn = v * c[j][x] - u * s[j][x];
                int pos = k == 0 ? x % L : k == 1 ? x / L % L : x / (L * L) % L; double h = 2 * Math.PI * n * pos / L; w[f][x / S3][0] += sn * Math.cos(h); w[f][x / S3][1] += sn * Math.sin(h); } }
            int A = (k + 1) % 3, B = (k + 2) % 3;
            for (int t = 0; t <= T / 2; t++) for (int z = 0; z < T; z++) { int y = (z + t) % T; double m = 1.0 / (3.0 * T * S3);
                out[n - 1][0][t] += m * dot(w[k][z], w[k][y]); out[n - 1][1][t] += m / 2 * (dot(w[A][z], w[A][y]) + dot(w[B][z], w[B][y])); out[n - 1][2][t] += m / 2 * (dot(w[A][z], w[B][y]) + dot(w[B][z], w[A][y])); } }
        return out;
    }
    static final int RL = 6;
    /** Two opposite still charges R apart, held for the whole time of the grid: the line of turns through time at each place, times the undoing of another. */
    double[] lines() {
        int S = L * L * L; double[] C = new double[S], D = new double[S], o = new double[RL + 1]; for (int x = 0; x < S; x++) { double p = 1, q = 0; for (int t = 0; t < T; t++) { int y = x + t * S; double a = p * c[3][y] - q * s[3][y]; q = p * s[3][y] + q * c[3][y]; p = a; } C[x] = p; D[x] = q; }
        for (int d = 0; d < 3; d++) for (int x = 0; x < S; x++) { int y = x; for (int R = 1; R <= RL; R++) { y = up[d][y]; o[R] += (C[x] * C[y] + D[x] * D[y]) / (3.0 * S); } } return o;
    }
    static List<double[]> lineChain(int L, int T, double b, long seed, boolean hot, int warm, int bins, int per) { SingleForce f = new SingleForce(L, T, b, seed, hot); for (int i = 0; i < warm; i++) f.sweep(i % 3 != 0); List<double[]> l = new ArrayList<>();
        for (int n = 0; n < bins; n++) { double[] a = new double[RL + 1]; for (int m = 0; m < per; m++) { f.sweep(false); f.sweep(true); f.sweep(true); double[] o = f.lines(); for (int R = 1; R <= RL; R++) a[R] += o[R] / per; } l.add(a); } return l; }
    /** Pull between R-1 and R from the lines, and a, its share of the pull of a still charge. */
    static String lineReport(double b, int L, int T, List<double[]> l) { double[] g = still(L); StringBuilder o = new StringBuilder(String.format("b = %.2f, grid %d^3 x %d%n", b, L, T)); int n = l.size();
        for (int R = 2; R <= RL; R++) { double[] v = new double[n + 1]; for (int k = 0; k <= n; k++) { double p = 0, q = 0; for (int i = 0; i < n; i++) if (i != k) { p += l.get(i)[R - 1]; q += l.get(i)[R]; } v[k] = Math.log(p / q) / T; } double e = 0; for (int k = 0; k < n; k++) e += (v[k] - v[n]) * (v[k] - v[n]); double h = 4 * Math.PI * (g[R] - g[R - 1]), w = Math.sqrt(e * (n - 1) / n); o.append(String.format("  R %d  pull %s   a %s%n", R, show(new double[]{v[n], w}), show(new double[]{v[n] / h, w / h}))); }
        return o.toString(); }
    static double dot(double[] a, double[] b) { return a[0] * b[0] + a[1] * b[1]; }

    /** One over distance on the same grid, for a still charge: G(0) - G(R), the wave with no shape left out. 4 pi (G(0)-G(R)) is 1/R up to a constant far out. */
    static double[] still(int L) { double[] g = new double[RL + 1]; for (int i = 0; i < L; i++) for (int j = 0; j < L; j++) for (int k = 0; k < L; k++) if (i + j + k > 0) { double q = 0; for (int m : new int[]{i, j, k}) q += 4 * Math.pow(Math.sin(Math.PI * m / L), 2); for (int R = 0; R <= RL; R++) g[R] += (1 - Math.cos(2 * Math.PI * i * R / L)) / q / (L * L * L); } return g; }

    record Bin(double sq, double[][] W, double[][][] rip) {}
    static List<Bin> chain(int L, int T, double b, long seed, boolean hot, int warm, int bins, int per, int smooth) {
        SingleForce f = new SingleForce(L, T, b, seed, hot); for (int i = 0; i < warm; i++) f.sweep(i % 3 != 0); List<Bin> l = new ArrayList<>();
        for (int n = 0; n < bins; n++) { double q = 0; double[][] W = new double[RM + 1][TM + 1]; double[][][] P = new double[2][3][T / 2 + 1];
            for (int m = 0; m < per; m++) { f.sweep(false); f.sweep(true); f.sweep(true); q += f.square() / per; double[][] w = f.loops(smooth); double[][][] p = f.ripple();
                for (int i = 0; i <= RM; i++) for (int j = 0; j <= TM; j++) W[i][j] += w[i][j] / per; for (int i = 0; i < 2; i++) for (int j = 0; j < 3; j++) for (int t = 0; t <= T / 2; t++) P[i][j][t] += p[i][j][t] / per; }
            l.add(new Bin(q, W, P)); }
        return l;
    }
    interface Of { double of(List<Bin> l); }
    static double mean(List<Bin> l, java.util.function.ToDoubleFunction<Bin> f) { return l.stream().mapToDouble(f).average().getAsDouble(); }
    /** Value and error, leaving out one bin at a time. */
    static double[] jack(List<Bin> l, Of f) { int n = l.size(); double a = f.of(l), v = 0; for (int i = 0; i < n; i++) { List<Bin> m = new ArrayList<>(l); m.remove(i); double d = f.of(m) - a; v += d * d; } return new double[]{a, Math.sqrt(v * (n - 1) / n)}; }
    static String show(double[] a) { return Double.isNaN(a[0]) || Double.isNaN(a[1]) ? "   lost in noise   " : String.format("%8.4f +- %.4f", a[0], a[1]); }
    static double V(List<Bin> l, int R, int t) { return Math.log(mean(l, x -> x.W()[R][t]) / mean(l, x -> x.W()[R][t + 1])); }
    static double F(List<Bin> l, int R, int t) { return V(l, R, t) - V(l, R - 1, t); }
    /** Energy of a wave from two neighboring times, both ways round the time of the grid. */
    static double E(List<Bin> l, int n, int kind, int t, int T) { double q = mean(l, x -> x.rip()[n][kind][t]) / mean(l, x -> x.rip()[n][kind][t + 1]); if (!(q > 1)) return Double.NaN; double lo = 1e-6, hi = 20; for (int i = 0; i < 80; i++) { double m = (lo + hi) / 2; if (Math.cosh(m * (T / 2.0 - t)) / Math.cosh(m * (T / 2.0 - t - 1)) < q) lo = m; else hi = m; } return lo; }

    static void report(double b, int L, int T, List<Bin> l) {
        StringBuilder o = new StringBuilder();
        o.append(String.format("%n== b = %.2f, grid %d^3 x %d, %d bins ==%nmean cosine of a unit square %s%n", b, L, T, l.size(), show(jack(l, x -> mean(x, Bin::sq)))));
        o.append("pull between R-1 and R steps from loops, read at three times (slow to settle if it fades: see lines)\n");
        for (int R = 2; R <= RM; R++) { o.append(" R ").append(R); for (int t = 2; t <= 4; t++) { int q = R, w = t; o.append("  ").append(show(jack(l, x -> F(x, q, w)))); } o.append('\n'); }
        for (int n = 0; n < 2; n++) { int N = n; double p = Math.pow(2 * Math.sin(Math.PI * (n + 1) / L), 2);
            o.append(String.format("ripple, %d wave(s) across: along/across its path %s, one across with the other %s%n", n + 1, show(jack(l, x -> mean(x, y -> y.rip()[N][0][0]) / mean(x, y -> y.rip()[N][1][0]))), show(jack(l, x -> mean(x, y -> y.rip()[N][2][0]) / mean(x, y -> y.rip()[N][1][0])))));
            o.append("  along/across, both later over across at the start:"); for (int t = 1; t < 5; t++) { int w = t; o.append("  time ").append(t).append(' ').append(show(jack(l, x -> mean(x, y -> y.rip()[N][0][w]) / mean(x, y -> y.rip()[N][1][0])))).append(" / ").append(show(jack(l, x -> mean(x, y -> y.rip()[N][1][w]) / mean(x, y -> y.rip()[N][1][0])))); } o.append('\n');
            for (int t = 0; t < 5; t++) { int w = t; o.append(String.format("  time %d-%d  E %s (no mass: %.4f)   mass^2 %s%n", t, t + 1, show(jack(l, x -> E(x, N, 1, w, T))), 2 * asinh(Math.sqrt(p) / 2), show(jack(l, x -> Math.pow(2 * Math.sinh(E(x, N, 1, w, T) / 2), 2) - p)))); } }
        System.out.print(o);
    }
    static double asinh(double x) { return Math.log(x + Math.sqrt(x * x + 1)); }
    static double bessel(int n, double x) { double t = 1, a = 0; for (int i = 1; i <= n; i++) t *= x / 2 / i; for (int k = 0; k < 60; k++) { a += t; t *= x * x / 4 / (k + 1) / (k + 1 + n); } return a; }

    public static void main(String[] args) {
        String mode = args.length > 0 ? args[0] : "run"; long t0 = System.nanoTime();
        if (mode.equals("check")) {
            SingleForce f = new SingleForce(6, 8, 1.1, 5, true); for (int i = 0; i < 50; i++) f.sweep(i % 2 == 1);
            double a = f.square(); double[][] w = f.loops(4); double[][][] p = f.ripple(); f.rename(); double[][] w2 = f.loops(4); double[][][] p2 = f.ripple(); double d = Math.abs(a - f.square());
            for (int i = 0; i <= RM; i++) for (int j = 0; j <= TM; j++) d = Math.max(d, Math.abs(w[i][j] - w2[i][j])); for (int i = 0; i < 2; i++) for (int j = 0; j < 3; j++) for (int t = 0; t <= 4; t++) d = Math.max(d, Math.abs(p[i][j][t] - p2[i][j][t]));
            System.out.printf("renaming every node at random changes nothing measured by more than %.1e%n", d);
            f = new SingleForce(6, 8, 1.1, 5, true); double e = f.square(); f.sweep(true); System.out.printf("one unsmoothed loop 1x1 against the squares: %s%n", Math.abs(new SingleForce(4, 8, 1, 3, false).loops(0)[1][1] - 1) < 1e-12);
            IntStream.range(0, 2).parallel().forEach(i -> { double b = i == 0 ? 0.3 : 10; List<Bin> l = chain(8, 8, b, 11 + i, i == 0, 300, 10, 40, 0); double u = bessel(1, b) / bessel(0, b);
                System.out.printf("b = %.1f: mean cosine %s, known %.5f%n", b, show(jack(l, x -> mean(x, Bin::sq))), i == 0 ? u + 4 * Math.pow(u, 5) : 1 - 1 / (4 * b) - 1 / (32 * b * b)); });
            List<List<Bin>> ls = IntStream.range(0, 4).parallel().mapToObj(i -> chain(12, 16, 10, 40 + i, false, 300, 8, 15, 10)).toList(); List<Bin> l = ls.stream().flatMap(List::stream).toList();
            System.out.printf("b = 10, where turns are small: a should be near 1/(4 pi (b - 1/4)) = %.5f, and mass^2 near 0%n", 1 / (4 * Math.PI * 9.75)); report(10, 12, 16, l);
        } else if (mode.equals("scan")) {
            double[] bs = {0.90, 0.95, 0.98, 1.00, 1.01, 1.02, 1.04, 1.07, 1.10}; System.out.println("mean cosine of a unit square on 8^4, started from random turns and from none");
            String[] out = new String[bs.length]; IntStream.range(0, bs.length).parallel().forEach(i -> { double[] v = new double[2]; for (int h = 0; h < 2; h++) { SingleForce f = new SingleForce(8, 8, bs[i], 70 + 2 * i + h, h == 0); for (int k = 0; k < 600; k++) f.sweep(k % 3 != 0); for (int k = 0; k < 900; k++) { f.sweep(k % 3 != 0); if (k % 3 == 2) v[h] += f.square() / 300; } } out[i] = String.format("b %.2f   %.4f   %.4f", bs[i], v[0], v[1]); });
            for (String x : out) System.out.println(x);
        } else if (mode.equals("run")) {
            double[] bs = {0.90, 1.00, 1.10, 1.50}; int chains = 3, L = 12, T = 16; int bins = 10, per = args.length > 1 ? Integer.parseInt(args[1]) : 25;
            List<List<Bin>> all = IntStream.range(0, bs.length * chains).parallel().mapToObj(i -> chain(L, T, bs[i / chains], 900 + i, bs[i / chains] < 1.011, 600, bins, per, 10)).toList();
            for (int i = 0; i < bs.length; i++) { List<Bin> l = new ArrayList<>(); for (int k = 0; k < chains; k++) l.addAll(all.get(i * chains + k)); report(bs[i], L, T, l); }
        }
        if (mode.equals("lines")) {
            double[] bs = {0.90, 1.00, 1.05, 1.10, 1.30, 1.50, 2.00, 10.0}; int k = 2, per = 60, bins = 10; List<List<double[]>> all = IntStream.range(0, 2 * bs.length * k).parallel().mapToObj(i -> { int j = i / k / 2, T = i / k % 2 == 0 ? 4 : 6; return lineChain(12, T, bs[j], 5000 + i, bs[j] < 1.011, 600, bins, per); }).toList();
            for (int i = 0; i < 2 * bs.length; i++) { List<double[]> l = new ArrayList<>(); for (int m = 0; m < k; m++) l.addAll(all.get(i * k + m)); System.out.print(lineReport(bs[i / 2], 12, i % 2 == 0 ? 4 : 6, l)); }
        }
        if (mode.equals("ripple10")) { int T = 16, L = 12; List<Bin> l = IntStream.range(0, 10).parallel().mapToObj(i -> chain(L, T, 10, 7000 + i, false, 300, 6, 40, 0)).flatMap(List::stream).toList();
            for (int n = 0; n < 2; n++) { int N = n; double E = 2 * asinh(Math.sin(Math.PI * (n + 1) / L)); for (int t = 1; t < 8; t++) { int w = t; System.out.printf("waves %d time %d: size over that at 0 %s, known %.4f%n", n + 1, t, show(jack(l, x -> mean(x, y -> y.rip()[N][1][w]) / mean(x, y -> y.rip()[N][1][0]))), Math.cosh(E * (8 - t)) / Math.cosh(E * 8)); } } }
        System.out.printf("%n%.0f s%n", (System.nanoTime() - t0) / 1e9);
    }
}
