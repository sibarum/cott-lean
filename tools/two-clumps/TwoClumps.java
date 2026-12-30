import java.util.*;
import java.util.stream.*;

/**
 * Two clumps of points that only attract, orbiting each other. Every point pulls every other, 1/distance^2, pulls adding; no clump is put in as a thing.
 * Run: java TwoClumps.java > results.txt
 *
 * Written before the first run.
 *  Pass, after 10 orbits: each clump keeps 90% of its points, its half-size stays within a factor 1.5, the distance between the two within 10%, energy within 1%.
 *  Expected: a swarm in balance passes at 256 points a clump and does worse with fewer. Points that start at rest fall in, throw some out and settle smaller. Clumps started close together merge.
 *
 * Second round, added after the first failed, same pass mark. Farther apart: expected to hold longer against each other, but few points then have time to leak away.
 *  Points that push back, (0.5)^2/distance^4 beside the pull and settled at rest first: expected to pass. That push is put in by hand and nothing here explains it.
 *
 * Put in by hand: the pull is softened below a distance of 0.1 (a clump is about 1), so that two points passing very close do not wreck the run; and the starting swarm, a known
 * one in balance (Plummer's). Units: a clump weighs 1 and its points are equal.
 */
public class TwoClumps {
    static final double SOFT2 = 0.1 * 0.1, DT = 0.02;

    record Case(String name, int n, double far, double heat, double orbits, double push) {
        Case(String name, int n, double far, double heat, double orbits) { this(name, n, far, heat, orbits, 0); }
    }

    public static void main(String[] args) {
        List<Case> cases = List.of(new Case("swarm, 32 points a clump", 32, 10, 1, 10), new Case("swarm, 64", 64, 10, 1, 10), new Case("swarm, 128", 128, 10, 1, 10),
                new Case("swarm, 256", 256, 10, 1, 10), new Case("256, starting at rest inside", 256, 10, 0, 10), new Case("swarm, 256, close together", 256, 2.5, 1, 10),
                new Case("SECOND ROUND: swarm, 128, farther", 128, 20, 1, 10), new Case("SECOND ROUND: swarm, 128, farther still", 128, 30, 1, 10), new Case("SECOND ROUND: swarm, 256, farther", 256, 20, 1, 10),
                new Case("SECOND ROUND: 64 points that push back", 64, 10, 0, 10, 0.5), new Case("SECOND ROUND: 128 points that push back", 128, 10, 0, 10, 0.5),
                new Case("SECOND ROUND: 128 points that push back, close", 128, 4, 0, 10, 0.5));
        System.out.println("kept: share of its own points still held by each clump. size: distance from its middle that holds half of them, over the start.");
        System.out.println("apart: distance between the clumps, over the start. turned: orbits made, and those two single points would have made.");
        cases.parallelStream().map(TwoClumps::run).forEachOrdered(System.out::print);
    }

    static String run(Case c) {
        int n = c.n, all = 2 * n;
        Random rnd = new Random(c.n + 17);
        double[][] x = new double[3][all], v = new double[3][all], a = new double[3][all];
        double speed = Math.sqrt(2 / c.far);                     // of one round the other, for a circle
        for (int k = 0; k < 2; k++) {
            swarm(rnd, x, v, k * n, n, c.heat);
            if (c.push > 0) settle(x, v, k * n, n, c.push);
            for (int i = k * n; i < (k + 1) * n; i++) { x[0][i] += (k == 0 ? -1 : 1) * c.far / 2; v[1][i] += (k == 0 ? -1 : 1) * speed / 2; }
        }
        double period = 2 * Math.PI * c.far / speed, e0 = pull(x, a, n, c.push) + moving(v, n);
        StringBuilder s = new StringBuilder(String.format("%n%s, %.1f apart%n   orbit   kept A   kept B   size A   size B    apart   turned   two points   energy error%n", c.name, c.far));
        double[] size0 = null;
        double angle = 0, last = Math.PI * 0, min = 9, worstSize = 1, worstApart = 0, e = e0;
        boolean started = false;
        int steps = (int) Math.round(c.orbits * period / DT), next = 0;
        double[][] m = new double[2][];
        for (int t = 0; t <= steps; t++) {
            if (t % 25 == 0) {
                m = new double[][]{middle(x, 0, n), middle(x, n, n)};
                double now = Math.atan2(m[1][1] - m[0][1], m[1][0] - m[0][0]);
                if (started) angle += Math.IEEEremainder(now - last, 2 * Math.PI);
                last = now; started = true;
            }
            if (t >= next * period / DT - 0.5) {
                double[] ka = kept(x, v, 0, n, m), kb = kept(x, v, 1, n, m);
                if (size0 == null) size0 = new double[]{ka[1], kb[1]};
                double apart = Math.sqrt(IntStream.range(0, 3).mapToDouble(d -> 0).sum() + sq(m[0], m[1])) / c.far;
                e = Math.abs((energy(x, v, n, c.push) - e0) / e0);
                min = Math.min(min, Math.min(ka[0], kb[0]));
                for (double r : new double[]{ka[1] / size0[0], kb[1] / size0[1]}) worstSize = Math.max(worstSize, Math.max(r, 1 / r));
                worstApart = Math.max(worstApart, Math.abs(apart - 1));
                if (next % 2 == 0 || next == 1) s.append(String.format("   %5d %7.1f%% %7.1f%% %8.2f %8.2f %8.3f %8.3f %12d %14.1e%n", next, 100 * ka[0], 100 * kb[0], ka[1] / size0[0], kb[1] / size0[1], apart, angle / (2 * Math.PI), next, e));
                next++;
            }
            for (int d = 0; d < 3; d++) for (int i = 0; i < all; i++) { v[d][i] += a[d][i] * DT / 2; x[d][i] += v[d][i] * DT; }
            pull(x, a, n, c.push);
            for (int d = 0; d < 3; d++) for (int i = 0; i < all; i++) v[d][i] += a[d][i] * DT / 2;
        }
        s.append(String.format("   %s: fewest kept %.0f%%, size within a factor %.2f, distance within %.0f%%, energy within %.2f%%%n",
                min >= 0.9 && worstSize <= 1.5 && worstApart <= 0.1 && e <= 0.01 ? "PASS" : "FAIL", 100 * min, worstSize, 100 * worstApart, 100 * e));
        return s.toString();
    }

    static double sq(double[] a, double[] b) { double s = 0; for (int d = 0; d < 3; d++) s += (a[d] - b[d]) * (a[d] - b[d]); return s; }

    /** Plummer's swarm: weight 1, its energy -1/4, cut off at 5. */
    static void swarm(Random r, double[][] x, double[][] v, int from, int n, double heat) {
        double scale = 3 * Math.PI / 16;
        double[] mx = new double[3], mv = new double[3];
        for (int i = from; i < from + n; i++) {
            double rad;
            do rad = 1 / Math.sqrt(Math.pow(1 - r.nextDouble(), -2 / 3.0) - 1); while (rad * scale > 5);
            double q, g;
            do { q = r.nextDouble(); g = r.nextDouble() * 0.1; } while (g > q * q * Math.pow(1 - q * q, 3.5));
            double speed = heat * q * Math.sqrt(2) * Math.pow(1 + rad * rad, -0.25) / Math.sqrt(scale);
            double[] u = dir(r), w = dir(r);
            for (int d = 0; d < 3; d++) { x[d][i] = u[d] * rad * scale; v[d][i] = w[d] * speed; mx[d] += x[d][i] / n; mv[d] += v[d][i] / n; }
        }
        for (int i = from; i < from + n; i++) for (int d = 0; d < 3; d++) { x[d][i] -= mx[d]; v[d][i] -= mv[d]; }
    }
    /** A clump alone, slowed down until its points rest against each other. */
    static void settle(double[][] x, double[][] v, int from, int n, double push) {
        double[][] y = new double[3][], u = new double[3][n], a = new double[3][n];
        for (int d = 0; d < 3; d++) y[d] = Arrays.copyOfRange(x[d], from, from + n);
        for (int t = 0; t < 20000; t++) {
            pull(y, a, n, push);
            for (int d = 0; d < 3; d++) for (int i = 0; i < n; i++) { u[d][i] = (u[d][i] + a[d][i] * DT) * 0.98; y[d][i] += u[d][i] * DT; }
        }
        for (int d = 0; d < 3; d++) { System.arraycopy(y[d], 0, x[d], from, n); Arrays.fill(v[d], from, from + n, 0); }
    }

    static double[] dir(Random r) { double x = r.nextGaussian(), y = r.nextGaussian(), z = r.nextGaussian(), s = Math.sqrt(x * x + y * y + z * z); return new double[]{x / s, y / s, z / s}; }

    /** Every point's pull from every other. Returns the energy of the pulls. */
    static double pull(double[][] p, double[][] a, int n, double push) {
        double push2 = push * push;
        double[] x = p[0], y = p[1], z = p[2], ax = a[0], ay = a[1], az = a[2];
        int all = x.length;
        double w = 1.0 / n, e = 0;
        Arrays.fill(ax, 0); Arrays.fill(ay, 0); Arrays.fill(az, 0);
        for (int i = 0; i < all; i++) {
            double xi = x[i], yi = y[i], zi = z[i], sx = 0, sy = 0, sz = 0;
            for (int j = i + 1; j < all; j++) {
                double dx = x[j] - xi, dy = y[j] - yi, dz = z[j] - zi, r2 = dx * dx + dy * dy + dz * dz + SOFT2, h = 1 / Math.sqrt(r2), k = push2 * h * h, f = w * h * h * h * (1 - k);
                e -= h * (1 - k / 3);
                sx += f * dx; sy += f * dy; sz += f * dz;
                ax[j] -= f * dx; ay[j] -= f * dy; az[j] -= f * dz;
            }
            ax[i] += sx; ay[i] += sy; az[i] += sz;
        }
        return e * w * w;
    }
    static double moving(double[][] v, int n) { double e = 0; for (double[] c : v) for (double u : c) e += u * u / 2 / n; return e; }
    static double energy(double[][] x, double[][] v, int n, double push) { return pull(x, new double[3][x[0].length], n, push) + moving(v, n); }

    /** The middle of a clump: the average of its points, taken again over those near it until it settles, so that strays do not drag it. */
    static double[] middle(double[][] x, int from, int n) {
        double[] m = new double[3];
        double r = 1e9;
        for (int k = 0; k < 12; k++) {
            double[] s = new double[3]; int c = 0;
            for (int i = from; i < from + n; i++) {
                double[] p = {x[0][i], x[1][i], x[2][i]};
                if (sq(p, m) < r * r) { for (int d = 0; d < 3; d++) s[d] += p[d]; c++; }
            }
            if (c > 0) for (int d = 0; d < 3; d++) m[d] = s[d] / c;
            r = k == 0 ? 20 : Math.max(2, r * 0.6);
        }
        return m;
    }

    /** Points of clump k that it still holds: too slow to leave it, by its own pull alone, and nearer to it than to the other. And the distance that holds half of them. */
    static double[] kept(double[][] x, double[][] v, int k, int n, double[][] mid) {
        int from = k * n;
        double[] mv = new double[3]; int c = 0;
        for (int i = from; i < from + n; i++) if (sq(new double[]{x[0][i], x[1][i], x[2][i]}, mid[k]) < 4) { for (int d = 0; d < 3; d++) mv[d] += v[d][i]; c++; }
        for (int d = 0; d < 3; d++) mv[d] /= Math.max(1, c);
        List<Double> dist = new ArrayList<>();
        for (int i = from; i < from + n; i++) {
            double[] p = {x[0][i], x[1][i], x[2][i]};
            double e = 0;
            for (int d = 0; d < 3; d++) e += (v[d][i] - mv[d]) * (v[d][i] - mv[d]) / 2;
            for (int j = from; j < from + n; j++) if (j != i) e -= 1.0 / n / Math.sqrt(sq(p, new double[]{x[0][j], x[1][j], x[2][j]}) + SOFT2);
            if (e < 0 && sq(p, mid[k]) < sq(p, mid[1 - k])) dist.add(Math.sqrt(sq(p, mid[k])));
        }
        Collections.sort(dist);
        return new double[]{dist.size() / (double) n, dist.isEmpty() ? 0 : dist.get(dist.size() / 2)};
    }
}
