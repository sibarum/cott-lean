import java.nio.file.*;
import java.util.*;
import java.util.stream.IntStream;

/**
 * What a line costs per step as the grid of PairForce is warmed, and so how many routes it hides. Nothing but the turns on links is on the grid.
 * Run: java -Xmx8g WarmLine.java > warm-line-results.txt        (checks only: java WarmLine.java check. Again from warm-line-data.txt: java WarmLine.java read. Timing and choice of smoothing, other seeds: java WarmLine.java try)
 *
 * A time of L steps is a temperature T = 1/L. The turn picked up once round in time is a line that closes on itself, L steps long. Summed over a plane, its likeness to the same line z steps
 * away falls as exp(-E z), with no term in 1/z. E / L is the cost of the line per step, k(T). It is the free energy of a line between two fixed ends, per step of its length.
 *
 * From k alone:   hidden per step  s = -dk/dT  (divide by ln 2 for bits),   energy per step  e = k + T s.
 * Where k reaches 0, e / s is T by this definition. So e / s is no test. The test is whether the whole curve k(T) is that of counted routes.
 *
 * Expected, written before the first run. Counting all wiggles of a line without thickness (known, string theory; quoted from memory) gives
 *     k(T) = K sqrt(1 - T^2 / T0^2),   T0^2 = 3 K / (2 pi),   so T0 = 0.69 sqrt(K).
 * K is not fitted here: sqrt(K) = 0.266 at b = 2.4, the middle of our two values in results.txt (0.263 and 0.269, which are the range used).
 *  1. k / K = 0.89, 0.84, 0.73, 0.63, 0.42 for L = 12, 10, 8, 7, 6
 *  2. The four coldest agree within errors and the range of K. L = 6 is close to letting go (published: 5.4 steps or so at this b) and may miss.
 *  3. Hidden: about 0.3 bits per step of line when cold (L = 12 to 10), about 0.7 at L = 7.
 * After a short trial with other seeds (L = 12 and 7) and before the run: 12 smoothings of 4, 12 and 30, and narrower grids, since the noise does not depend on the width. Nothing else changed.
 * Against counted routes: k the same at all L up to a sudden drop, or two or more of the four coldest off by more than 3 errors after the range of K is allowed for.
 */
public class WarmLine {
    static final double B = 2.4, ROOT = 0.266, LOW = 0.263, HIGH = 0.269;
    static final int CHAINS = 16, REST = 6, SMOOTH = 12;
    static final int[] TIME = {12, 10, 8, 7, 6}, SPACE = {16, 16, 16, 20, 28}, FROM = {2, 2, 3, 3, 4}, EACH = {500, 500, 500, 300, 250};     // E is read from planes FROM and FROM + 1 apart

    /** Links averaged with their surroundings in the three directions other than 'not', so that planes across 'not' stay apart. */
    static double[] smooth(PairForce g, double[] v, int not, int times) {
        double[] t = new double[4], s = new double[4], w = v.clone(); v = v.clone();
        for (int k = 0; k < times; k++) {
            for (int x = 0; x < g.sites; x++) for (int d = 0; d < 4; d++) if (d != not) {
                Arrays.fill(s, 0); int e = g.up[d][x];
                for (int n = 0; n < 4; n++) if (n != d && n != not) {
                    t[0] = 1; t[1] = t[2] = t[3] = 0;
                    PairForce.mul(t, v, PairForce.at(e, n), false); PairForce.mul(t, v, PairForce.at(g.up[n][x], d), true); PairForce.mul(t, v, PairForce.at(x, n), true);
                    for (int i = 0; i < 4; i++) s[i] += t[i];
                    int f = g.down[n][x];
                    t[0] = 1; t[1] = t[2] = t[3] = 0;
                    PairForce.mul(t, v, PairForce.at(g.down[n][e], n), true); PairForce.mul(t, v, PairForce.at(f, d), true); PairForce.mul(t, v, PairForce.at(f, n), false);
                    for (int i = 0; i < 4; i++) s[i] += t[i];
                }
                int at = PairForce.at(x, d);
                double a = v[at] + 0.5 * s[0], b = v[at + 1] - 0.5 * s[1], c = v[at + 2] - 0.5 * s[2], h = v[at + 3] - 0.5 * s[3], m = 1 / Math.sqrt(a * a + b * b + c * c + h * h);
                w[at] = a * m; w[at + 1] = b * m; w[at + 2] = c * m; w[at + 3] = h * m;
            }
            double[] old = v; v = w; w = old;
        }
        return v;
    }
    /** For each plane across d: the mean of the turn picked up once round in time. */
    static double[] planes(PairForce g, double[] v, int d) {
        int n = g.size[0]; double[] sum = new double[n], t = new double[4];
        int[] stride = {1, n, n * n};
        for (int s = 0; s < n * n * n; s++) {
            t[0] = 1; t[1] = t[2] = t[3] = 0;
            for (int x = s, i = 0; i < g.size[3]; i++) { PairForce.mul(t, v, PairForce.at(x, 3), false); x = g.up[3][x]; }
            sum[s / stride[d] % n] += t[0] / (n * n);
        }
        return sum;
    }
    /** Likeness of planes z apart, z = 0 to half the grid, averaged over the three directions. */
    static void likeness(PairForce g, int times, double[] into, double share) {
        int n = g.size[0];
        for (int d = 0; d < 3; d++) {
            double[] p = planes(g, smooth(g, g.u, d, times), d);
            for (int z = 0; z <= n / 2; z++) for (int x = 0; x < n; x++) into[z] += p[x] * p[(x + z) % n] / (3 * n) * share;
        }
    }
    /** E from planes z and z + 1 apart on a grid that closes after n. NaN if there is none. */
    static double energy(double[] c, int z, int n) {
        double q = c[z] / c[z + 1]; if (!(q > 1)) return Double.NaN;
        double lo = 0, hi = 20;
        for (int i = 0; i < 80; i++) { double e = (lo + hi) / 2; if (ratio(e, z, n) < q) lo = e; else hi = e; }
        return (lo + hi) / 2;
    }
    static double ratio(double e, int z, int n) { return Math.exp(e) * (1 + Math.exp(-e * (n - 2 * z))) / (1 + Math.exp(-e * (n - 2 * z - 2))); }

    static double line(double root, double t) { return root * root * Math.sqrt(Math.max(0, 1 - t * t * 2 * Math.PI / 3 / (root * root))); }

    static double[] chain(int time, int space, int warm, int each, long seed) {
        PairForce g = new PairForce(space, time, B, seed); g.sweeps(warm);
        double[] c = new double[space / 2 + 1];
        for (int i = 0; i < each; i++) { g.sweeps(REST); likeness(g, SMOOTH, c, 1.0 / each); }
        return c;
    }
    static double[] mean(double[][] c, int without) {
        double[] m = new double[c[0].length]; int n = c.length - (without < 0 ? 0 : 1);
        for (int i = 0; i < c.length; i++) if (i != without) for (int z = 0; z < m.length; z++) m[z] += c[i][z] / n;
        return m;
    }
    /** E and its error, leaving out one chain at a time. */
    static double[] read(double[][] c, int z, int n) {
        double all = energy(mean(c, -1), z, n), v = 0;
        for (int i = 0; i < c.length; i++) { double one = energy(mean(c, i), z, n); v += (one - all) * (one - all); }
        return new double[]{all, Math.sqrt(v * (c.length - 1) / c.length)};
    }

    static void check() {
        PairForce g = new PairForce(6, 4, B, 5);
        double[] p = planes(g, smooth(g, g.u, 1, 3), 1);
        System.out.printf("no turns anywhere: every plane 1: %.1e off%n", Arrays.stream(p).map(x -> Math.abs(x - 1)).max().orElse(9));
        g.sweeps(20);
        double[][] before = new double[3][]; for (int d = 0; d < 3; d++) before[d] = planes(g, smooth(g, g.u, d, 5), d);
        double[] name = new double[4 * g.sites];                 // rename every node by a turn of its own: nothing measured may change
        for (int s = 0; s < g.sites; s++) { double m = 0; for (int i = 0; i < 4; i++) { name[4 * s + i] = g.r.nextDouble() - 0.5; m += name[4 * s + i] * name[4 * s + i]; } for (int i = 0; i < 4; i++) name[4 * s + i] /= Math.sqrt(m); }
        double[] t = new double[4];
        for (int s = 0; s < g.sites; s++) for (int d = 0; d < 4; d++) {
            System.arraycopy(name, 4 * s, t, 0, 4); PairForce.mul(t, g.u, PairForce.at(s, d), false); PairForce.mul(t, name, 4 * g.up[d][s], true); System.arraycopy(t, 0, g.u, PairForce.at(s, d), 4);
        }
        double off = 0; for (int d = 0; d < 3; d++) { double[] q = planes(g, smooth(g, g.u, d, 5), d); for (int z = 0; z < 6; z++) off = Math.max(off, Math.abs(q[z] - before[d][z])); }
        System.out.printf("renaming the nodes changes nothing: %.1e off%n", off);
        double[] c = smooth(g, g.u, 2, 5);                        // turning a link in one plane may not be felt in another
        int s0 = g.at(new int[]{1, 2, 3, 1}); double[] a = planes(g, c, 2);
        for (int d = 0; d < 4; d++) if (d != 2) { g.u[PairForce.at(s0, d)] *= -1; g.u[PairForce.at(s0, d) + 1] *= -1; g.u[PairForce.at(s0, d) + 2] *= -1; g.u[PairForce.at(s0, d) + 3] *= -1; }
        double[] b = planes(g, smooth(g, g.u, 2, 5), 2); double other = 0; for (int z = 0; z < 6; z++) if (z != 3) other = Math.max(other, Math.abs(a[z] - b[z]));
        System.out.printf("planes stay apart: own plane moves by %.3f, others by %.1e%n", Math.abs(a[3] - b[3]), other);
        double[] f = new double[11]; for (int z = 0; z <= 10; z++) f[z] = Math.cosh(0.3 * (z - 10));
        System.out.printf("E found again from a made-up fall of 0.3: %.6f%n", energy(f, 3, 20));
    }
    /** How long it takes, and which smoothing finds the lowest state soonest. Seeds not used in the run. */
    static void trial() {
        int[] levels = {4, 12, 30};
        for (int k : new int[]{0, 3}) {
            int time = TIME[k], space = SPACE[k], each = 12; long start = System.nanoTime();
            double[][][] c = new double[levels.length][CHAINS][space / 2 + 1];
            long[] spent = new long[2];
            IntStream.range(0, CHAINS).parallel().forEach(i -> {
                PairForce g = new PairForce(space, time, B, 900_000 + 100 * time + i); long a = System.nanoTime(); g.sweeps(150); long b = System.nanoTime();
                for (int n = 0; n < each; n++) { g.sweeps(REST); for (int l = 0; l < levels.length; l++) likeness(g, levels[l], c[l][i], 1.0 / each); }
                if (i == 0) { spent[0] = (b - a) / 150; spent[1] = (System.nanoTime() - b) / each; }
            });
            System.out.printf("L = %d: %.0f s, one sweep %.0f ms, one reading with its sweeps (all three smoothings) %.0f ms%n", time, (System.nanoTime() - start) / 1e9, spent[0] / 1e6, spent[1] / 1e6);
            for (int l = 0; l < levels.length; l++) { System.out.printf("   smoothed %2d: E at", levels[l]); for (int z = 0; z < 5; z++) { double[] e = read(c[l], z, space); System.out.printf("  %d: %.3f +- %.3f", z, e[0], e[1]); } System.out.println(); }
        }
    }

    public static void main(String[] a) throws Exception {
        if (a.length > 0 && a[0].equals("check")) { check(); return; }
        if (a.length > 0 && a[0].equals("try")) { trial(); return; }
        boolean again = a.length > 0 && a[0].equals("read"); Path kept = Path.of("warm-line-data.txt"); int warm = 300, n = TIME.length;
        List<String> data = again ? Files.readAllLines(kept) : new ArrayList<>();
        double K = ROOT * ROOT; double[] k = new double[n], err = new double[n];
        System.out.printf("b = %.1f, sqrt(K) = %.3f (%.3f to %.3f), not fitted. %d chains, %s readings each, %d sweeps apart.%n%n", B, ROOT, LOW, HIGH, CHAINS, Arrays.toString(EACH), REST);
        System.out.println("E from planes z and z + 1 apart. * is the one chosen beforehand.");
        for (int j = 0; j < n; j++) {
            int time = TIME[j], space = SPACE[j], each = EACH[j], at = j * CHAINS;
            double[][] c = again ? IntStream.range(0, CHAINS).mapToObj(i -> Arrays.stream(data.get(at + i).split(" ")).skip(2).mapToDouble(Double::parseDouble).toArray()).toArray(double[][]::new) : IntStream.range(0, CHAINS).parallel().mapToObj(i -> chain(time, space, warm, each, 1000 * time + i)).toArray(double[][]::new);
            if (!again) { for (int i = 0; i < CHAINS; i++) { StringBuilder s = new StringBuilder(time + " " + i); for (double x : c[i]) s.append(" ").append(x); data.add(s.toString()); } Files.write(kept, data); }
            System.out.printf("   L = %2d, space %d:", time, space);
            for (int z = 0; z < 8; z++) { double[] e = read(c, z, space); System.out.printf("  %.4f +- %.4f%s", e[0], e[1], z == FROM[j] ? "*" : ""); }
            System.out.println();
            double[] e = read(c, FROM[j], space); k[j] = e[0] / time; err[j] = e[1] / time;
        }
        System.out.println("\nCost of the line per step. Off: in errors, the nearest in the range of K.");
        System.out.println("   L    T / T0    k                     k / K     counted   (range of K)        off");
        for (int j = 0; j < n; j++) {
            double t = 1.0 / TIME[j], p = line(ROOT, t), lo = line(LOW, t), hi = line(HIGH, t), off = k[j] < lo ? (k[j] - lo) / err[j] : k[j] > hi ? (k[j] - hi) / err[j] : 0;
            System.out.printf("   %2d   %.3f     %.5f +- %.5f    %.3f     %.5f   (%.5f to %.5f)  %.1f%n", TIME[j], t / (ROOT * Math.sqrt(1.5 / Math.PI)), k[j], err[j], k[j] / K, p, lo, hi, off);
        }
        System.out.println("\nHidden in one step of line, from the change of k between two temperatures, and the energy per step there.");
        System.out.println("   L           bits              counted    energy / K    counted");
        for (int j = 0; j + 1 < n; j++) {
            double t1 = 1.0 / TIME[j], t2 = 1.0 / TIME[j + 1], m = (t1 + t2) / 2, w = t2 - t1, s = (k[j] - k[j + 1]) / w, q = (line(ROOT, t1) - line(ROOT, t2)) / w;
            System.out.printf("   %2d to %2d    %.3f +- %.3f    %.3f      %.3f         %.3f%n", TIME[j], TIME[j + 1], s / Math.log(2), Math.hypot(err[j], err[j + 1]) / w / Math.log(2), q / Math.log(2),
                ((k[j] + k[j + 1]) / 2 + m * s) / K, ((line(ROOT, t1) + line(ROOT, t2)) / 2 + m * q) / K);
        }
    }
}
