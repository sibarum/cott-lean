import java.util.*;
import java.util.stream.*;

/**
 * The force made by turns on links that act on pairs (unit quaternions), on a grid of four directions. Nothing else is on the grid.
 * Run: java PairForce.java > results.txt
 *
 * One rule: a set of links is as likely as exp(b x sum over unit squares of the cosine part of the turn round the square). b is the only number put in.
 * One time direction can be made short: that is a temperature of 1 / (its length).
 *
 * Expected, written before the first run. The numbers are published ones for this well studied system (SU(2) lattice gauge theory), quoted from memory:
 *  1. mean cosine of a unit square: 0.569, 0.602, 0.630 at b = 2.2, 2.3, 2.4
 *  2. two fixed charges are pulled together by a force that does not fall off, K per step^2; sqrt(K) = 0.47, 0.37, 0.27 at the same b
 *  3. the pull lets go at a temperature: b = 2.30 for a time of 4 steps, 2.37 for 5
 *  4. that temperature over sqrt(K) is a pure number, the same for each b: about 0.70
 *  The scale is set by 2 alone, taking sqrt(K) = 440 MeV (197 MeV fm = 1). Then 4 is the check.
 */
public class PairForce {
    final int[] size; final int sites; final int[][] up, down; final double[] u; final SplittableRandom r; final double b;

    PairForce(int space, int time, double b, long seed) {
        size = new int[]{space, space, space, time}; sites = space * space * space * time; this.b = b; r = new SplittableRandom(seed);
        up = new int[4][sites]; down = new int[4][sites]; u = new double[16 * sites];
        for (int s = 0; s < sites; s++) {
            int[] c = {s % space, s / space % space, s / space / space % space, s / space / space / space};
            for (int d = 0; d < 4; d++) {
                int keep = c[d];
                c[d] = (keep + 1) % size[d]; up[d][s] = at(c);
                c[d] = (keep + size[d] - 1) % size[d]; down[d][s] = at(c);
                c[d] = keep;
                u[at(s, d)] = 1;
            }
        }
    }
    int at(int[] c) { return ((c[3] * size[2] + c[2]) * size[1] + c[1]) * size[0] + c[0]; }
    static int at(int s, int d) { return (4 * s + d) * 4; }

    // o = o * (link or its undoing)
    static void mul(double[] o, double[] v, int k, boolean back) {
        double a = o[0], b = o[1], c = o[2], d = o[3], w = v[k], x = back ? -v[k + 1] : v[k + 1], y = back ? -v[k + 2] : v[k + 2], z = back ? -v[k + 3] : v[k + 3];
        o[0] = a * w - b * x - c * y - d * z; o[1] = a * x + b * w + c * z - d * y; o[2] = a * y - b * z + c * w + d * x; o[3] = a * z + b * y - c * x + d * w;
    }
    /** The sum of the ways back from the far end of a link round its squares, over directions below 'dirs'. */
    void around(double[] v, int s, int d, int dirs, double[] sum, double[] t) {
        Arrays.fill(sum, 0);
        int e = up[d][s];
        for (int n = 0; n < dirs; n++) if (n != d) {
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            mul(t, v, at(e, n), false); mul(t, v, at(up[n][s], d), true); mul(t, v, at(s, n), true);
            for (int i = 0; i < 4; i++) sum[i] += t[i];
            int f = down[n][s];
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            mul(t, v, at(down[n][e], n), true); mul(t, v, at(f, d), true); mul(t, v, at(f, n), false);
            for (int i = 0; i < 4; i++) sum[i] += t[i];
        }
    }
    void sweep(boolean flip) {
        double[] s = new double[4], t = new double[4], n = new double[4];
        for (int d = 0; d < 4; d++) for (int x = 0; x < sites; x++) {
            around(u, x, d, 4, s, t);
            double k = Math.sqrt(s[0] * s[0] + s[1] * s[1] + s[2] * s[2] + s[3] * s[3]);
            for (int i = 0; i < 4; i++) s[i] /= k;
            int at = at(x, d);
            if (flip) {                                          // to the mirror place, equally likely: new = s* u* s*
                n[0] = s[0]; n[1] = -s[1]; n[2] = -s[2]; n[3] = -s[3];
                mul(n, u, at, true); mul(n, s, 0, true);
            } else {                                             // fresh from its neighbours (Kennedy and Pendleton)
                double a, q;
                do {
                    double c = Math.cos(2 * Math.PI * r.nextDouble());
                    q = -(Math.log(1 - r.nextDouble()) + c * c * Math.log(1 - r.nextDouble())) / (b * k);
                    a = r.nextDouble();
                } while (a * a > 1 - q / 2);
                double w = 1 - q, h = Math.sqrt(Math.max(0, 1 - w * w)), z = 2 * r.nextDouble() - 1, p = 2 * Math.PI * r.nextDouble(), l = Math.sqrt(1 - z * z);
                n[0] = w; n[1] = h * l * Math.cos(p); n[2] = h * l * Math.sin(p); n[3] = h * z;
                mul(n, s, 0, true);
            }
            double m = 1 / Math.sqrt(n[0] * n[0] + n[1] * n[1] + n[2] * n[2] + n[3] * n[3]);
            for (int i = 0; i < 4; i++) u[at + i] = n[i] * m;
        }
    }
    void sweeps(int n) { for (int i = 0; i < n; i++) { sweep(false); sweep(true); sweep(true); } }

    double square() {
        double sum = 0; double[] t = new double[4];
        for (int s = 0; s < sites; s++) for (int d = 0; d < 4; d++) for (int e = 0; e < d; e++) {
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            mul(t, u, at(s, d), false); mul(t, u, at(up[d][s], e), false); mul(t, u, at(up[e][s], d), true); mul(t, u, at(s, e), true);
            sum += t[0];
        }
        return sum / 6 / sites;
    }
    /** Links in space averaged with their surroundings, which finds the state of lowest energy sooner and changes no force. */
    double[] smooth(int times) {
        double[] v = u.clone(), s = new double[4], t = new double[4];
        for (int k = 0; k < times; k++) {
            double[] w = v.clone();
            for (int x = 0; x < sites; x++) for (int d = 0; d < 3; d++) {
                around(v, x, d, 3, s, t);
                int at = at(x, d); double m = 0;
                double[] n = {v[at] + 0.5 * s[0], v[at + 1] - 0.5 * s[1], v[at + 2] - 0.5 * s[2], v[at + 3] - 0.5 * s[3]};
                for (double q : n) m += q * q;
                for (int i = 0; i < 4; i++) w[at + i] = n[i] / Math.sqrt(m);
            }
            v = w;
        }
        return v;
    }
    static final int FAR = 6, LONG = 5;
    /** Loops of far steps in space and long steps in time. */
    double[][] loops() {
        double[] v = smooth(10);
        double[][] sum = new double[FAR + 1][LONG + 1];
        double[][] side = new double[FAR + 1][4 * sites], post = new double[LONG + 1][4 * sites];
        run(v, 3, LONG, post);
        double[] t = new double[4];
        for (int d = 0; d < 3; d++) {
            run(v, d, FAR, side);
            for (int s = 0; s < sites; s++) {
                int x = s;
                for (int f = 1; f <= FAR; f++) {
                    x = up[d][x];
                    int y = s;
                    for (int l = 1; l <= LONG; l++) {
                        y = up[3][y];
                        t[0] = 1; t[1] = t[2] = t[3] = 0;
                        mul(t, side[f], 4 * s, false); mul(t, post[l], 4 * x, false); mul(t, side[f], 4 * y, true); mul(t, post[l], 4 * s, true);
                        sum[f][l] += t[0] / 3 / sites;
                    }
                }
            }
        }
        return sum;
    }
    void run(double[] v, int d, int far, double[][] out) {
        for (int s = 0; s < sites; s++) out[0][4 * s] = 1;
        double[] t = new double[4];
        for (int s = 0; s < sites; s++) {
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            int x = s;
            for (int f = 1; f <= far; f++) { mul(t, v, at(x, d), false); x = up[d][x]; System.arraycopy(t, 0, out[f], 4 * s, 4); }
        }
    }
    /** The mean over space of the turn picked up going once round in time: zero while charges are held, not zero once they are free. */
    double round() {
        double sum = 0; int space = sites / size[3]; double[] t = new double[4];
        for (int s = 0; s < space; s++) {
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            for (int x = s, i = 0; i < size[3]; i++) { mul(t, u, at(x, 3), false); x = up[3][x]; }
            sum += t[0];
        }
        return sum / space;
    }

    /** Energy at distance f from loops one step longer: c + K f - (pi / 12) / f, the last term that of any thin string. Fitted for f = 2 to 5. */
    static double[] fit(double[][] w, int l) {
        double n = 0, x = 0, y = 0, xx = 0, xy = 0;
        for (int f = 2; f <= 5; f++) {
            double e = Math.log(w[f][l] / w[f][l + 1]) + Math.PI / 12 / f, g = 1.0 / (f * f);
            n += g; x += g * f; y += g * e; xx += g * f * f; xy += g * f * e;
        }
        double k = (n * xy - x * y) / (n * xx - x * x);
        return new double[]{Math.sqrt(Math.max(0, k)), k};
    }
    static String pull(double b, int bins, int each) {
        PairForce g = new PairForce(12, 12, b, (long) (b * 1000));
        g.sweeps(80);
        double[][][] w = new double[bins][FAR + 1][LONG + 1]; double[] sq = new double[bins];
        for (int i = 0; i < bins; i++) for (int k = 0; k < each; k++) {
            g.sweeps(2);
            double[][] l = g.loops(); sq[i] += g.square() / each;
            for (int f = 0; f <= FAR; f++) for (int t = 0; t <= LONG; t++) w[i][f][t] += l[f][t] / each;
        }
        StringBuilder s = new StringBuilder(String.format("   %.2f   %.4f", b, Arrays.stream(sq).average().orElse(0)));
        for (int l = 2; l <= 3; l++) {                           // errors by leaving out one bin at a time
            double all = fit(mean(w, -1), l)[0], v = 0;
            for (int i = 0; i < bins; i++) { double one = fit(mean(w, i), l)[0]; v += (one - all) * (one - all); }
            s.append(String.format("     %.3f +- %.3f", all, Math.sqrt(v * (bins - 1) / bins)));
        }
        double[][] m = mean(w, -1);
        s.append("    ");
        for (int f = 1; f <= 5; f++) s.append(String.format(" %.3f", Math.log(m[f][2] / m[f][3])));
        return s.append("\n").toString();
    }
    static double[][] mean(double[][][] w, int without) {
        double[][] m = new double[FAR + 1][LONG + 1];
        for (int i = 0; i < w.length; i++) if (i != without) for (int f = 0; f <= FAR; f++) for (int t = 0; t <= LONG; t++) m[f][t] += w[i][f][t] / (w.length - (without < 0 ? 0 : 1));
        return m;
    }
    static double[] heat(int time, int space, double b, int n) {
        PairForce g = new PairForce(space, time, b, (long) (b * 1000) + time);
        g.sweeps(150);
        double a = 0, a2 = 0, a4 = 0;
        for (int i = 0; i < n; i++) { g.sweeps(1); double p = g.round(); a += Math.abs(p) / n; a2 += p * p / n; a4 += p * p * p * p / n; }
        return new double[]{b, a, (a2 - a * a) * space * space * space, 1 - a4 / (3 * a2 * a2)};
    }

    public static void main(String[] args) {
        System.out.println("1 and 2. Grid 12^4. Mean cosine of a unit square; sqrt(K) from loops 2 to 3 and 3 to 4 steps long in time; energy of two charges 1 to 5 steps apart.");
        System.out.println("   b      square     sqrt(K), 2-3        sqrt(K), 3-4         energy");
        List<java.util.function.Supplier<String>> jobs = new ArrayList<>();
        for (double b : new double[]{2.2, 2.3, 2.4}) jobs.add(() -> pull(b, 10, 9));
        double[] at4 = {2.20, 2.25, 2.28, 2.30, 2.32, 2.35, 2.40}, at5 = {2.30, 2.34, 2.36, 2.38, 2.40, 2.45};
        for (double b : at4) jobs.add(() -> row(4, heat(4, 10, b, 1200)));
        for (double b : at5) jobs.add(() -> row(5, heat(5, 12, b, 700)));
        List<String> out = jobs.parallelStream().map(java.util.function.Supplier::get).toList();
        for (int i = 0; i < 3; i++) System.out.print(out.get(i));
        System.out.println("\n3. Warm grids, 4 steps of time and 10^3 of space, then 5 and 12^3. Turn picked up once round in time: its size, how much it wavers, and a shape number (0 held, 0.67 free).");
        System.out.println("   time   b       size    wavers   shape");
        for (int i = 3; i < out.size(); i++) System.out.print(out.get(i));
    }
    static String row(int time, double[] h) { return String.format("   %d      %.2f   %.4f   %6.2f   %.3f%n", time, h[0], h[1], h[2], h[3]); }
}
