import java.nio.file.*;
import java.util.*;
import java.util.stream.IntStream;

/**
 * WarmLine found a line 7 steps round to cost 8% less than counted routes say, at b = 2.4. Is that the line, or the size of the step?
 * Run each part, then read: java -Xmx6g StepSize.java warm 0, and so on for warm and cold, 0 to 2. They add to step-size-data.txt. java StepSize.java read > step-size-results.txt. Checks: java StepSize.java check
 *
 * The same length of line, 1.85 over sqrt(K), at three sizes of step: 5 steps at b = 2.3, 7 at 2.4, 10 at 2.5. A step is about 0.17, 0.12 and 0.085 fm.
 * At each: the cost k of the warm line, as in WarmLine, and the cold sqrt(K), as in ColdLine. All windows, widths and smoothings are those of b = 2.4 scaled to the same lengths.
 * The value for 2.4 is measured afresh with new seeds: the old one was looked into because it was low, so it is not used in the verdict.
 *
 * r = k / counted(K, T), with the errors of both. Fixed before the first run: a step matters as its square, so two accounts are fitted to the three r, each with one number:
 *     the grid:  r = 1 - c K        (K is the pull per step squared, so it goes as the square of the step; r goes to 1)
 *     the line:  r = the same at all three
 * An account is out if chi^2 is above 5.99 for 2 (the 95% limit). If both are in or both are out, this does not decide. Also given: both numbers free, r = r0 - c K, and r0 with its error.
 *
 * Expected, written before the first run: sqrt(K) near 0.37 at 2.3 and 0.19 at 2.5 (published, from memory). The published melting points over sqrt(K) in README.md, 0.682 for 4 steps, 0.692 for 5 and 0.709 for
 * ever finer grids, move by 2 to 4%. That is about 3 to 6% in k at this length, so I expect the grid to be part of it, and r to rise from 2.3 to 2.5.
 */
public class StepSize {
    static final double[] B = {2.3, 2.4, 2.5};
    static final int[] TIME = {5, 7, 10}, SPACE = {14, 20, 24}, SMOOTH = {6, 12, 20}, FROM = {2, 3, 4}, READ = {1200, 600, 250};       // warm
    static final int[] SIZE = {12, 16, 24}, SPREAD = {10, 20, 40}, NEAR = {2, 3, 4}, FAR = {5, 7, 10}, LONG = {3, 4, 6}, EACH = {400, 150, 40};    // cold: V from loops LONG to LONG + 1, f = NEAR to FAR
    static final int CHAINS = 16, REST = 6; static final Path KEPT = Path.of("step-size-data.txt");

    /** Loops f = 0 to far in space, and first, first + 1, first + 2 steps in time. */
    static void loops(PairForce g, double[] v, int far, int first, double[] into, double share) {
        double[][] post = new double[3][4 * g.sites]; double[] t = new double[4], side = new double[4 * g.sites]; int[][] top = new int[3][g.sites];
        for (int s = 0; s < g.sites; s++) {
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            for (int l = 1, x = s; l <= first + 2; l++) { PairForce.mul(t, v, PairForce.at(x, 3), false); x = g.up[3][x]; if (l >= first) { System.arraycopy(t, 0, post[l - first], 4 * s, 4); top[l - first][s] = x; } }
        }
        int[] end = new int[g.sites];
        for (int d = 0; d < 3; d++) {
            Arrays.fill(side, 0); for (int s = 0; s < g.sites; s++) { side[4 * s] = 1; end[s] = s; }
            for (int f = 1; f <= far; f++) {
                for (int s = 0; s < g.sites; s++) { System.arraycopy(side, 4 * s, t, 0, 4); PairForce.mul(t, v, PairForce.at(end[s], d), false); System.arraycopy(t, 0, side, 4 * s, 4); end[s] = g.up[d][end[s]]; }
                for (int l = 0; l < 3; l++) { double sum = 0; for (int s = 0; s < g.sites; s++) {
                    System.arraycopy(side, 4 * s, t, 0, 4); PairForce.mul(t, post[l], 4 * end[s], false); PairForce.mul(t, side, 4 * top[l][s], true); PairForce.mul(t, post[l], 4 * s, true); sum += t[0];
                } into[3 * f + l] += sum / 3 / g.sites * share; }
            }
        }
    }
    static double[] cold(int j, int i, int each) {
        PairForce g = new PairForce(SIZE[j], SIZE[j], B[j], 300_000 + 1000 * j + i); g.sweeps(200); double[] o = new double[3 * FAR[j] + 3];
        for (int k = 0; k < each; k++) { g.sweeps(REST); loops(g, ColdLine.means(g, g.smooth(SPREAD[j])), FAR[j], LONG[j], o, 1.0 / each); }
        return o;
    }
    static double[] warm(int j, int i, int each) {
        PairForce g = new PairForce(SPACE[j], TIME[j], B[j], 200_000 + 1000 * j + i); g.sweeps(300); double[] o = new double[SPACE[j] / 2 + 1];
        for (int k = 0; k < each; k++) { g.sweeps(REST); WarmLine.likeness(g, SMOOTH[j], o, 1.0 / each); }
        return o;
    }
    static double[][] kept(List<String> all, String kind, int j) {
        return all.stream().filter(s -> s.startsWith(kind + " " + j + " ")).map(s -> Arrays.stream(s.split(" ")).skip(3).mapToDouble(Double::parseDouble).toArray()).toArray(double[][]::new);
    }
    static double energy(double[] m, int f, int l) { return Math.log(m[3 * f + l] / m[3 * f + l + 1]); }
    /** sqrt(K) from V = c + K f - (pi / 12) / f. */
    static double root(double[] m, double[] err, int j, int l) {
        double n = 0, x = 0, y = 0, xx = 0, xy = 0;
        for (int f = NEAR[j]; f <= FAR[j]; f++) { double e = energy(m, f, l) + Math.PI / 12 / f, g = 1 / (err[f] * err[f]); n += g; x += g * f; y += g * e; xx += g * f * f; xy += g * f * e; }
        return Math.sqrt((n * xy - x * y) / (n * xx - x * x));
    }
    static double[] root(double[][] c, int j, int l) {
        double[] all = WarmLine.mean(c, -1), err = new double[FAR[j] + 1];
        for (int f = NEAR[j]; f <= FAR[j]; f++) { int ff = f; err[f] = ColdLine.error(IntStream.range(0, c.length).mapToDouble(i -> energy(WarmLine.mean(c, i), ff, l)).toArray(), energy(all, f, l)); }
        double r = root(all, err, j, l);
        return new double[]{r, ColdLine.error(IntStream.range(0, c.length).mapToDouble(i -> root(WarmLine.mean(c, i), err, j, l)).toArray(), r)};
    }
    static void read() throws Exception {
        List<String> all = Files.readAllLines(KEPT); double[] r = new double[3], e = new double[3], K = new double[3];
        for (int j = 0; j < 3; j++) {
            double[][] w = kept(all, "warm", j), c = kept(all, "cold", j); double[] q = root(c, j, 0), later = root(c, j, 1), k = WarmLine.read(w, FROM[j], SPACE[j]); double t = 1.0 / TIME[j], cost = k[0] / TIME[j];
            System.out.printf("b = %.1f, %d steps round%n   E from planes z and z + 1 apart (* chosen beforehand):", B[j], TIME[j]);
            for (int z = 0; z < FROM[j] + 4; z++) { double[] x = WarmLine.read(w, z, SPACE[j]); System.out.printf("  %.4f +- %.4f%s", x[0], x[1], z == FROM[j] ? "*" : ""); }
            double f = WarmLine.line(q[0], t), slope = (WarmLine.line(q[0] + 1e-5, t) - WarmLine.line(q[0] - 1e-5, t)) / 2e-5;
            K[j] = q[0] * q[0]; r[j] = cost / f; e[j] = r[j] * Math.hypot(k[1] / k[0], slope * q[1] / f);
            System.out.printf("%n   cold sqrt(K) %.4f +- %.4f, from loops one step longer %.4f +- %.4f%n   T / T0 %.3f   k %.5f +- %.5f   counted %.5f   r = %.3f +- %.3f%n%n", q[0], q[1], later[0], later[1], t / (q[0] * Math.sqrt(1.5 / Math.PI)), cost, k[1] / TIME[j], f, r[j], e[j]);
        }
        double n = 0, x = 0, y = 0, xx = 0, xy = 0, yy = 0, dx = 0, dy = 0;
        for (int j = 0; j < 3; j++) { double g = 1 / (e[j] * e[j]), d = 1 - r[j]; n += g; x += g * K[j]; y += g * d; xx += g * K[j] * K[j]; xy += g * K[j] * d; yy += g * d * d; }
        double grid = xy / xx, line = y / n, det = n * xx - x * x, c = (n * xy - x * y) / det, r0 = 1 - (xx * y - x * xy) / det;
        System.out.printf("the grid: r = 1 - %.2f K          chi^2 %.1f for 2%nthe line: r = %.3f               chi^2 %.1f for 2     (out above 5.99)%nboth free: r = %.3f - %.2f K, the first +- %.3f%n", grid, yy - xy * xy / xx, 1 - line, yy - y * y / n, r0, c, Math.sqrt(xx / det));
    }
    static void check() {
        PairForce g = new PairForce(8, 8, 2.4, 3); g.sweeps(20); double[] v = ColdLine.means(g, g.smooth(3)), o = new double[3 * 5 + 3]; double[][] p = new double[ColdLine.FAR + 1][ColdLine.LONG + 1];
        loops(g, v, 5, 3, o, 1); ColdLine.loops(g, v, p, 1); double off = 0; for (int f = 1; f <= 5; f++) for (int l = 0; l < 3; l++) off = Math.max(off, Math.abs(o[3 * f + l] - p[f][3 + l]));
        System.out.printf("loops as in ColdLine: %.1e off%n", off);
        for (int j = 0; j < 3; j++) { int jj = j; for (String kind : new String[]{"warm", "cold"}) { long a = System.nanoTime(); int few = 3;
            IntStream.range(0, CHAINS).parallel().forEach(i -> { PairForce h = kind.equals("warm") ? new PairForce(SPACE[jj], TIME[jj], B[jj], i) : new PairForce(SIZE[jj], SIZE[jj], B[jj], i);
                for (int k = 0; k < few; k++) { h.sweeps(REST); if (kind.equals("warm")) WarmLine.likeness(h, SMOOTH[jj], new double[SPACE[jj] / 2 + 1], 1); else loops(h, ColdLine.means(h, h.smooth(SPREAD[jj])), FAR[jj], LONG[jj], new double[3 * FAR[jj] + 3], 1); } });
            double s = (System.nanoTime() - a) / 1e9 / few; System.out.printf("   %s %d: %.2f s a reading, about %.0f minutes in all%n", kind, j, s, s * ((kind.equals("warm") ? READ : EACH)[j] + 20) / 60); } }
    }
    public static void main(String[] a) throws Exception {
        if (a[0].equals("check")) { check(); return; }
        if (a[0].equals("read")) { read(); return; }
        int j = Integer.parseInt(a[1]); boolean w = a[0].equals("warm");
        List<String> out = IntStream.range(0, CHAINS).parallel().mapToObj(i -> { StringBuilder s = new StringBuilder(a[0] + " " + j + " " + i); for (double x : w ? warm(j, i, READ[j]) : cold(j, i, EACH[j])) s.append(" ").append(x); return s.toString(); }).toList();
        Files.write(KEPT, out, StandardOpenOption.CREATE, StandardOpenOption.APPEND);
    }
}
