import java.util.*;

/**
 * Two atoms on one link. The link is a pair (p, q) of Gaussian integers, as A sees B: u = {p.re, p.im, q.re, q.im}.
 * Its place is (x + iy, z) = (2 p q*, |p|^2 - |q|^2), its distance r = |p|^2 + |q|^2.
 * B sees A in the opposite direction: the pair (-q*, p*), turned by B's own turn.
 * Run: java TwoAtoms.java > results.txt
 */
public class TwoAtoms {
    static final Random RND = new Random(20261229);

    static double[] place(double[] u) {
        return new double[]{2 * (u[0] * u[2] + u[1] * u[3]), 2 * (u[1] * u[2] - u[0] * u[3]), u[0] * u[0] + u[1] * u[1] - u[2] * u[2] - u[3] * u[3]};
    }
    static double size(double[] u) { double s = 0; for (double c : u) s += c * c; return s; }
    static double[] back(double[] u) { return new double[]{-u[2], u[3], u[0], -u[1]}; }
    static double[] add(double[] a, double k, double[] b) { double[] c = new double[a.length]; for (int i = 0; i < c.length; i++) c[i] = a[i] + k * b[i]; return c; }
    static double far(double[] a, double[] b) { return Math.sqrt(size(add(a, -1, b))); }

    /** A turn: the matrix (a, b; -b*, a*) with |a|^2 + |b|^2 = 1, on a pair. */
    static double[] turn(double[] g, double[] u) {
        double a = g[0], b = g[1], c = g[2], d = g[3];
        return new double[]{a * u[0] - b * u[1] + c * u[2] - d * u[3], a * u[1] + b * u[0] + c * u[3] + d * u[2],
                -c * u[0] - d * u[1] + a * u[2] + b * u[3], -c * u[1] + d * u[0] + a * u[3] - b * u[2]};
    }
    static double[] randomTurn() {
        double[] g = new double[4];
        for (int i = 0; i < 4; i++) g[i] = RND.nextGaussian();
        double s = Math.sqrt(size(g));
        for (int i = 0; i < 4; i++) g[i] /= s;
        return g;
    }
    static double[] undo(double[] g) { return new double[]{g[0], -g[1], -g[2], -g[3]}; }

    /** p s - q r, which has size 1 for neighbours. */
    static double[] det(double[] u, double[] w) {
        return new double[]{u[0] * w[2] - u[1] * w[3] - u[2] * w[0] + u[3] * w[1], u[0] * w[3] + u[1] * w[2] - u[2] * w[1] - u[3] * w[0]};
    }
    /** The part of the step along the shared turn: the imaginary part of the product of u* and w. */
    static double shared(double[] u, double[] w) { return u[0] * w[1] - u[1] * w[0] + u[2] * w[3] - u[3] * w[2]; }

    static double[] cross(double[] a, double[] b) { return new double[]{a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]}; }

    /** Position, velocity and acceleration at u + n w, if time passes at 2 r for each step. */
    static double[][] motion(double[] u, double[] w) {
        double r = size(u), dr = 0;
        for (int i = 0; i < 4; i++) dr += 2 * u[i] * w[i];
        double[] x = place(u), plus = place(add(u, 1, w)), minus = place(add(u, -1, w)), d1 = new double[3], d2 = new double[3], v = new double[3], a = new double[3];
        for (int i = 0; i < 3; i++) {
            d1[i] = (plus[i] - minus[i]) / 2; d2[i] = plus[i] - 2 * x[i] + minus[i];       // exact, since places are quadratic in n
            v[i] = d1[i] / (2 * r);
            a[i] = (d2[i] / (2 * r) - d1[i] * dr / (2 * r * r)) / (2 * r);
        }
        return new double[][]{x, v, a};
    }

    public static void main(String[] args) {
        // 1. There and back, for any turn of B
        double worst = 0, same = 0, step = 0;
        for (int k = 0; k < 100000; k++) {
            double[] u = whole(), w = whole(), g = randomTurn();
            double[] v = turn(g, back(u));                                   // A, as B sees it
            worst = Math.max(worst, far(back(turn(undo(g), v)), add(new double[4], -1, u)));
            double[] here = place(u), there = place(turn(undo(g), v));
            same = Math.max(same, far(there, new double[]{-here[0], -here[1], -here[2]}));
            step = Math.max(step, far(turn(g, back(add(u, 1, w))), add(v, 1, turn(g, back(w)))));
        }
        System.out.println("100000 random links, each with a random turn of B. Largest error of:");
        System.out.printf("  there and back is minus the pair      %.1e%n  B sees A in the opposite place         %.1e%n  a step seen by A is one step seen by B %.1e%n%n", worst, same, step);

        // 2. The pull of repeated steps, for neighbours
        List<double[][]> near = neighbours();
        TreeMap<Long, double[]> by = new TreeMap<>();
        double plain = 0, full = 0;
        for (double[][] e : near) {
            double[] u = e[0], w = e[1];
            double r = size(u), m = size(w) / 2, s = shared(u, w);
            double[][] q = motion(u, w);
            double[] rv = cross(q[0], q[1]), a = q[2];
            double scale = m / (r * r), err = 0, err2 = 0;
            for (int i = 0; i < 3; i++) {
                double newton = -m * q[0][i] / (r * r * r);
                double extra = s * s * q[0][i] / (r * r * r * r) + s * rv[i] / (r * r * r);
                err += Math.pow(a[i] - newton, 2); err2 += Math.pow(a[i] - newton - extra, 2);
            }
            err = Math.sqrt(err) / scale; err2 = Math.sqrt(err2) / scale;
            if (s == 0) plain = Math.max(plain, err); else full = Math.max(full, err2);
            double[] row = by.computeIfAbsent(Math.abs(Math.round(s)), k -> new double[3]);
            row[0]++; row[1] = Math.max(row[1], err); row[2] = Math.max(row[2], err2);
        }
        System.out.printf("%d pairs of neighbours (link u, step w), entries up to 4. m = |w|^2 / 2, s = the part of the step along the shared turn.%n", near.size());
        System.out.println("Largest error, as a share of m/r^2, of the pull being -m/r^2, and with the two extra terms s^2/r^3 outward and s (place x velocity)/r^3:");
        System.out.println("  |s|   pairs   -m/r^2 alone   with the s terms");
        by.forEach((s, row) -> System.out.printf("  %3d %7.0f   %12.1e   %12.1e%n", s, row[0], row[1], row[2]));

        // 3. Whole ticks: a step takes the sum of the two distances
        System.out.println("\nWhole ticks, along u + n w. Twice the area swept, over the total of ticks, two with s = 0 and one without:");
        for (double[][] e : new double[][][]{{{0, 0, 1, 0}, {1, 0, 0, 0}}, {{1, 0, 1, 0}, {2, 0, 1, 0}}, {{0, 1, 2, 0}, {1, 0, 0, 0}}}) {
            StringBuilder b = new StringBuilder();
            double[] u = e[0];
            for (int n = 0; n < 5; n++) {
                double[] next = add(u, 1, e[1]);
                b.append(String.format("  %.0f/%.0f", Math.sqrt(size(cross(place(u), place(next)))), size(u) + size(next)));
                u = next;
            }
            System.out.printf("  u %s w %s s %.0f:%s%n", Arrays.toString(e[0]), Arrays.toString(e[1]), shared(e[0], e[1]), b);
        }

        // 4. More than one atom at the far end: whose step?
        System.out.println("\nN atoms at one end, each giving a step of size 1 in its own direction, the steps added. m of the sum, over N/2:");
        for (int n : new int[]{1, 10, 100, 1000}) {
            double mean = 0, sq = 0;
            int runs = 4000;
            for (int k = 0; k < runs; k++) {
                double[] sum = new double[4];
                for (int i = 0; i < n; i++) sum = add(sum, 1, randomTurn());
                double m = size(sum) / n;
                mean += m / runs; sq += m * m / runs;
            }
            System.out.printf("  N %5d   mean %.3f   spread %.3f   (all lined up: %d)%n", n, mean, Math.sqrt(Math.max(0, sq - mean * mean)), n);
        }
    }

    static double[] whole() { double[] u = new double[4]; do for (int i = 0; i < 4; i++) u[i] = RND.nextInt(41) - 20; while (size(u) == 0); return u; }

    static List<double[][]> neighbours() {
        List<double[]> all = new ArrayList<>();
        for (int a = -4; a <= 4; a++) for (int b = -4; b <= 4; b++) for (int c = -4; c <= 4; c++) for (int d = -4; d <= 4; d++) if (a * a + b * b + c * c + d * d > 0) all.add(new double[]{a, b, c, d});
        List<double[][]> out = new ArrayList<>();
        for (int k = 0; k < 3000000; k++) {
            double[] u = all.get(RND.nextInt(all.size())), w = all.get(RND.nextInt(all.size())), t = det(u, w);
            if (t[0] * t[0] + t[1] * t[1] == 1) out.add(new double[][]{u, w});
        }
        return out;
    }
}
