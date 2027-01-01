import java.nio.file.*;
import java.util.*;
import java.util.stream.IntStream;

/**
 * The cold pull K at b = 2.4, to settle why all five points of WarmLine lie below the counted curve.
 * Run: java -Xmx6g ColdLine.java > cold-line-results.txt        (checks only: java ColdLine.java check)
 *
 * Another way of measuring than in WarmLine: two ends held still, f steps apart, on a grid 16 long in all four directions. Their energy V(f) is read from loops l and l + 1 steps long in time.
 * As in PairForce, with three changes: a larger grid, about 50 times the numbers, and each link in time replaced by its mean with all others held, which changes no mean for f of 2 or more.
 *
 * Fixed before the first run: V = c + K f - (pi / 12) / f for f = 3 to 7, loops 4 to 5 long, 20 smoothings. Beside it: the last number left free, and loops 3 to 4 and 5 to 6.
 *
 * Expected, written before the first run:
 *  - If counted routes are right and only K was off: sqrt(K) = 0.2616, the value fitted to the five warm points.
 *  - Published values in README.md are 0.266 to 0.269. If ours agrees with them, the counted curve is a little off at this size of step.
 * Mark: the five warm points against the curve, with K free inside its error here. chi^2 below 11.1 for 5 (the 95% limit): nothing is missing. Above: the counting is off.
 */
public class ColdLine {
    static final int FAR = 7, LONG = 6, CHAINS = 16, EACH = 150, REST = 6, SIZE = 16;

    /** I2(x) / I1(x): the mean cosine of a link pulled toward one place with strength x. */
    static double lean(double x) {
        double a = 1, b = 0.5, one = 0, two = 0;                 // terms of I1 and I2, both over x / 2; the second also over x / 2
        for (int k = 0; k < 80; k++) { one += a; two += b; a *= x * x / 4 / ((k + 1) * (k + 2)); b *= x * x / 4 / ((k + 1) * (k + 3)); }
        return two * x / 2 / one;
    }
    static double[] means(PairForce g, double[] v) {
        double[] s = new double[4], t = new double[4], w = v.clone();
        for (int x = 0; x < g.sites; x++) {
            g.around(g.u, x, 3, 4, s, t); double k = Math.sqrt(s[0] * s[0] + s[1] * s[1] + s[2] * s[2] + s[3] * s[3]), m = lean(g.b * k) / k; int at = PairForce.at(x, 3);
            w[at] = s[0] * m; w[at + 1] = -s[1] * m; w[at + 2] = -s[2] * m; w[at + 3] = -s[3] * m;
        }
        return w;
    }
    static void loops(PairForce g, double[] v, double[][] into, double share) {
        double[][] side = new double[FAR + 1][4 * g.sites], post = new double[LONG + 1][4 * g.sites]; double[] t = new double[4];
        g.run(v, 3, LONG, post);
        for (int d = 0; d < 3; d++) {
            g.run(v, d, FAR, side);
            for (int s = 0; s < g.sites; s++) for (int f = 1, x = s; f <= FAR; f++) {
                x = g.up[d][x];
                for (int l = 1, y = s; l <= LONG; l++) {
                    y = g.up[3][y];
                    System.arraycopy(side[f], 4 * s, t, 0, 4); PairForce.mul(t, post[l], 4 * x, false); PairForce.mul(t, side[f], 4 * y, true); PairForce.mul(t, post[l], 4 * s, true);
                    into[f][l] += t[0] / 3 / g.sites * share;
                }
            }
        }
    }
    static double[][] mean(double[][][] w, int without) {
        double[][] m = new double[FAR + 1][LONG + 1];
        for (int i = 0; i < w.length; i++) if (i != without) for (int f = 0; f <= FAR; f++) for (int l = 0; l <= LONG; l++) m[f][l] += w[i][f][l] / (w.length - (without < 0 ? 0 : 1));
        return m;
    }
    static double v(double[][] m, int f, int l) { return Math.log(m[f][l] / m[f][l + 1]); }
    static double error(double[] one, double all) { double v = 0; for (double x : one) v += (x - all) * (x - all); return Math.sqrt(v * (one.length - 1) / one.length); }

    /** Least squares for V = c + K f - a / f, f = 3 to 7. a is pi / 12, or free. Returns K, a. */
    static double[] fit(double[][] m, double[] err, int l, boolean free) {
        int n = free ? 3 : 2; double[][] q = new double[n][n + 1];
        for (int f = 3; f <= FAR; f++) {
            double[] h = {1, f, -1.0 / f}; double y = v(m, f, l) + (free ? 0 : Math.PI / 12 / f), g = 1 / (err[f] * err[f]);
            for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) q[i][j] += g * h[i] * h[j]; q[i][n] += g * h[i] * y; }
        }
        for (int i = 0; i < n; i++) for (int k = 0; k < n; k++) if (k != i) { double c = q[k][i] / q[i][i]; for (int j = i; j <= n; j++) q[k][j] -= c * q[i][j]; }
        return new double[]{q[1][n] / q[1][1], free ? q[2][n] / q[2][2] : Math.PI / 12};
    }

    static void check() {
        PairForce g = new PairForce(8, 8, 2.4, 77); g.sweeps(100); int n = 150; double x = 7, a = 0, c = 0;
        for (int i = 0; i < 200000; i++) { double p = Math.PI * (i + 0.5) / 200000, w = Math.exp(x * (Math.cos(p) - 1)) * Math.sin(p) * Math.sin(p); a += w; c += w * Math.cos(p); }
        System.out.printf("mean cosine of a pulled link, formula less sum: %.1e%n", lean(x) - c / a);
        double[][][] raw = new double[n][FAR + 1][LONG + 1], held = new double[n][FAR + 1][LONG + 1];
        for (int i = 0; i < n; i++) { g.sweeps(2); double[] v = g.smooth(5); loops(g, v, raw[i], 1); loops(g, means(g, v), held[i], 1); }
        System.out.println("loops with links as they are, with their means, and the difference in errors:");
        for (int[] q : new int[][]{{2, 1}, {2, 2}, {3, 2}, {3, 3}}) {
            double p = mean(raw, -1)[q[0]][q[1]], h = mean(held, -1)[q[0]][q[1]], e = 0;
            for (int i = 0; i < n; i++) { double y = raw[i][q[0]][q[1]] - held[i][q[0]][q[1]] - p + h; e += y * y; }
            System.out.printf("   %d by %d   %.5f  %.5f   %.1f%n", q[0], q[1], p, h, (p - h) / Math.sqrt(e / n / (n - 1)));
        }
    }

    public static void main(String[] a) throws Exception {
        if (a.length > 0 && a[0].equals("check")) { check(); return; }
        double[][][] w = IntStream.range(0, CHAINS).parallel().mapToObj(i -> {
            PairForce g = new PairForce(SIZE, SIZE, 2.4, 70_000 + i); g.sweeps(200); double[][] o = new double[FAR + 1][LONG + 1];
            for (int k = 0; k < EACH; k++) { g.sweeps(REST); loops(g, means(g, g.smooth(20)), o, 1.0 / EACH); }
            return o;
        }).toArray(double[][][]::new);
        double[][] m = mean(w, -1), err = new double[LONG][FAR + 1];
        System.out.printf("b = 2.4, grid %d^4, %d chains of %d readings.%n%nEnergy of two ends f steps apart%n   loops  ", SIZE, CHAINS, EACH); for (int f = 2; f <= FAR; f++) System.out.printf("  f = %d              ", f);
        for (int l = 2; l < LONG; l++) {
            System.out.printf("%n   %d to %d", l, l + 1);
            for (int f = 2; f <= FAR; f++) { int ff = f, ll = l; err[l][f] = error(IntStream.range(0, CHAINS).mapToDouble(i -> v(mean(w, i), ff, ll)).toArray(), v(m, f, l)); System.out.printf("   %.4f +- %.4f", v(m, f, l), err[l][f]); }
        }
        System.out.println("\n\nsqrt(K). * is the one chosen beforehand.\n   loops    last number pi/12        last number free");
        double root = 0, off = 0;
        for (int l = 3; l < LONG; l++) {
            int ll = l; double[][] r = new double[2][]; double[] free = fit(m, err[l], l, true);
            for (int k = 0; k < 2; k++) { boolean fr = k == 1; double all = Math.sqrt(fit(m, err[l], l, fr)[0]); r[k] = new double[]{all, error(IntStream.range(0, CHAINS).mapToDouble(i -> Math.sqrt(fit(mean(w, i), err[ll], ll, fr)[0])).toArray(), all)}; }
            System.out.printf("   %d to %d   %.4f +- %.4f%s       %.4f +- %.4f (%.3f)%n", l, l + 1, r[0][0], r[0][1], l == 4 ? "*" : " ", r[1][0], r[1][1], free[1]);
            if (l == 4) { root = r[0][0]; off = r[0][1]; }
        }
        List<String> data = Files.readAllLines(Path.of("warm-line-data.txt")); int n = WarmLine.TIME.length; double[][] k = new double[n][];
        for (int j = 0; j < n; j++) {
            int at = j * WarmLine.CHAINS; double[][] c = IntStream.range(0, WarmLine.CHAINS).mapToObj(i -> Arrays.stream(data.get(at + i).split(" ")).skip(2).mapToDouble(Double::parseDouble).toArray()).toArray(double[][]::new);
            k[j] = WarmLine.read(c, WarmLine.FROM[j], WarmLine.SPACE[j]); k[j][0] /= WarmLine.TIME[j]; k[j][1] /= WarmLine.TIME[j];
        }
        double best = 1e9, at = 0;
        for (double r = 0.24; r < 0.29; r += 1e-5) { double x = Math.pow((r - root) / off, 2); for (int j = 0; j < n; j++) x += Math.pow((k[j][0] - WarmLine.line(r, 1.0 / WarmLine.TIME[j])) / k[j][1], 2); if (x < best) { best = x; at = r; } }
        System.out.printf("%nThe five warm points and this K against the counted curve: chi^2 = %.1f for 5, at sqrt(K) = %.4f. Mark: 11.1%n   L    k / counted, with K as measured here%n", best, at);
        for (int j = 0; j < n; j++) System.out.printf("   %2d   %.3f +- %.3f%n", WarmLine.TIME[j], k[j][0] / WarmLine.line(root, 1.0 / WarmLine.TIME[j]), k[j][1] / WarmLine.line(root, 1.0 / WarmLine.TIME[j]));
    }
}
