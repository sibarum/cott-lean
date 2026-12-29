import java.util.*;

/**
 * The same links with fractions allowed: p and q are a + b i with a, b fractions, all that + and * and undoing them reach from 1 and i.
 * Run: java Fractions.java > fractions.txt
 */
public class Fractions {
    static final Random RND = new Random(20261229);

    /** Is n > 0 the size |a + b i|^2 of a fraction pair, that is, does every prime 3 mod 4 divide it an even number of times? */
    static boolean size(long n) {
        for (long p = 2; p * p <= n; p++) {
            int k = 0;
            while (n % p == 0) { n /= p; k++; }
            if (p % 4 == 3 && k % 2 == 1) return false;
        }
        return n % 4 != 3;
    }
    static boolean square(long n) { long r = Math.round(Math.sqrt((double) n)); return r * r == n; }

    public static void main(String[] args) {
        close(); orbit(); carry();
    }

    /**
     * Directions from real pairs (a, b): (2ab, a^2 - b^2)/(a^2 + b^2). Three of them close with lengths given by the law of sines, and the link i is a multiple of its
     * pair by some a + b i exactly when the three numbers D P (determinant times product of the other two pairs) agree up to sizes. A common factor only sets the scale.
     */
    static void close() {
        int targets = 300;
        System.out.println("1. Triangles with all three links in fractions, near " + targets + " random triangles (angles over 10 degrees):");
        for (double close : new double[]{0.03, 0.01, 0.003}) {
            int found = 0; long tries = 0; double worst = 0;
            for (int t = 0; t < targets; t++) {
                double a, b, c;
                do { a = RND.nextDouble() * Math.PI; b = RND.nextDouble() * Math.PI; c = Math.PI - a - b; } while (Math.min(Math.min(a, b), c) < Math.PI / 18);
                double[] want = {0, Math.PI - c, 2 * Math.PI - c - a};      // the directions of the three sides
                double turn = RND.nextDouble() * 2 * Math.PI;
                for (int k = 0; k < 200000; k++) {
                    tries++;
                    long[][] e = new long[3][];
                    double err = 0;
                    for (int i = 0; i < 3; i++) {
                        double h = (want[i] + turn) / 2, s = 30 + RND.nextDouble() * 1.5 / close;
                        e[i] = new long[]{Math.round(s * Math.cos(h)), Math.round(s * Math.sin(h))};
                        double off = 2 * Math.atan2(e[i][1], e[i][0]) - want[i] - turn;
                        err = Math.max(err, Math.abs(Math.IEEEremainder(off, 2 * Math.PI)));
                    }
                    if (err > close) continue;
                    long[] dp = new long[3];
                    for (int i = 0; i < 3; i++) {
                        long[] u = e[(i + 1) % 3], v = e[(i + 2) % 3];
                        dp[i] = (u[0] * v[1] - u[1] * v[0]) * (u[0] * v[0] + u[1] * v[1]);
                    }
                    if (dp[0] == 0 || dp[1] == 0 || dp[2] == 0 || dp[0] > 0 != dp[1] > 0 || dp[1] > 0 != dp[2] > 0) continue;
                    if (!alike(dp[0], dp[1]) || !alike(dp[1], dp[2])) continue;
                    // the lengths, up to one factor: dp[i] (a_i^2 + b_i^2); check that they close, exactly
                    long x = 0, z = 0;
                    for (int i = 0; i < 3; i++) { x += dp[i] * 2 * e[i][0] * e[i][1]; z += dp[i] * (e[i][0] * e[i][0] - e[i][1] * e[i][1]); }
                    if (x != 0 || z != 0) throw new IllegalStateException("does not close");
                    found++; worst = Math.max(worst, err);
                    break;
                }
            }
            System.out.printf("   every side within %.3f of its direction: found for %d of %d, after %.0f tries each on average%n", close, found, targets, tries / (double) targets);
        }
        System.out.println();
    }
    static boolean alike(long a, long b) {
        Map<Long, Integer> odd = new HashMap<>();
        for (long n : new long[]{Math.abs(a), Math.abs(b)}) {
            for (long p = 2; p * p <= n; p++) while (n % p == 0) { n /= p; if (p % 4 == 3) odd.merge(p, 1, Integer::sum); }
            if (n % 4 == 3) odd.merge(n, 1, Integer::sum);
        }
        return odd.values().stream().allMatch(k -> k % 2 == 0);
    }

    /** next = k current - previous with k a fraction: steps to go round, and whether the places lie on an ellipse about the other atom. */
    static void orbit() {
        System.out.println("2. next = k current - previous, k a fraction, from (1, 0), (k/2, 1/3). Steps for one round in place, and largest error of r = l - e.place:");
        for (long[] k : new long[][]{{1, 1}, {3, 2}, {8, 5}, {19, 10}, {199, 100}}) {
            double f = k[0] / (double) k[1];
            double[] prev = {1, 0}, cur = {f / 2, 1 / 3.0};
            List<double[]> at = new ArrayList<>();
            for (int n = 0; n < 200; n++) {
                at.add(new double[]{2 * prev[0] * prev[1], prev[0] * prev[0] - prev[1] * prev[1], prev[0] * prev[0] + prev[1] * prev[1]});
                double[] next = {f * cur[0] - prev[0], f * cur[1] - prev[1]};
                prev = cur; cur = next;
            }
            // r = l + a x + b z through three places, tested on the rest
            double[] s = solve(at.get(0), at.get(1), at.get(2));
            double err = 0;
            for (double[] p : at) err = Math.max(err, Math.abs(p[2] - s[0] - s[1] * p[0] - s[2] * p[1]) / p[2]);
            System.out.printf("   k = %3d/%-3d  round in %6.2f steps   ellipse with eccentricity %.3f, error %.0e%n", k[0], k[1], Math.PI / Math.acos(f / 2), Math.hypot(s[1], s[2]), err);
        }
        System.out.println();
    }
    static double[] solve(double[] p, double[] q, double[] r) {
        double a = q[0] - p[0], b = q[1] - p[1], c = q[2] - p[2], d = r[0] - p[0], e = r[1] - p[1], f = r[2] - p[2], det = a * e - b * d;
        double x = (c * e - b * f) / det, z = (a * f - c * d) / det;
        return new double[]{p[2] - x * p[0] - z * p[1], x, z};
    }

    /** One link of a closed triangle takes a step of a tenth, its atoms move half each: are the other two distances still fractions? */
    static void carry() {
        int top = 3;
        Map<List<Integer>, int[]> pairs = new HashMap<>();
        for (int a = -top; a <= top; a++) for (int b = -top; b <= top; b++) for (int c = -top; c <= top; c++) for (int d = -top; d <= top; d++)
            if (a != 0 || b != 0 || c != 0 || d != 0) pairs.putIfAbsent(at(a, b, c, d), new int[]{a, b, c, d});
        List<List<Integer>> places = new ArrayList<>(pairs.keySet());
        long steps = 0, one = 0, both = 0;
        for (var x : places) for (var y : places) {
            List<Integer> z = List.of(-x.get(0) - y.get(0), -x.get(1) - y.get(1), -x.get(2) - y.get(2));
            if (!pairs.containsKey(z)) continue;
            long cx = (long) x.get(1) * y.get(2) - x.get(2) * y.get(1), cy = (long) x.get(2) * y.get(0) - x.get(0) * y.get(2), cz = (long) x.get(0) * y.get(1) - x.get(1) * y.get(0);
            if (cx == 0 && cy == 0 && cz == 0) continue;
            int[] u = pairs.get(x);
            for (int k = 0; k < 5; k++) {
                int[] w = {RND.nextInt(5) - 2, RND.nextInt(5) - 2, RND.nextInt(5) - 2, RND.nextInt(5) - 2};
                List<Integer> to = at(10 * u[0] + w[0], 10 * u[1] + w[1], 10 * u[2] + w[2], 10 * u[3] + w[3]);
                long[] move = {to.get(0) - 100L * x.get(0), to.get(1) - 100L * x.get(1), to.get(2) - 100L * x.get(2)};
                if (move[0] == 0 && move[1] == 0 && move[2] == 0) continue;
                boolean p = square(length2(y, move)), q = square(length2(z, move));
                steps++; if (p || q) one++; if (p && q) both++;
            }
        }
        System.out.printf("3. A fraction step on one link of a closed triangle, the other two links following: %d steps.%n"
                + "   Another distance is still a fraction in %d, both are in %d.%n", steps, one, both);
    }
    static long length2(List<Integer> y, long[] move) { long s = 0; for (int i = 0; i < 3; i++) { long c = 200L * y.get(i) - move[i]; s += c * c; } return s; }
    static List<Integer> at(int a, int b, int c, int d) { return List.of(2 * (a * c + b * d), 2 * (b * c - a * d), a * a + b * b - c * c - d * d); }
}
