import java.util.*;
import java.util.stream.*;

/**
 * What a fixed probe receives from a source that restarts the count every tick. See PROTOCOL.md.
 * Run from this folder: java -Xmx6g CountField.java > results.txt
 */
public class CountField {
    static final int T = 2000;
    static final double CATALAN = 0.915965594177219;
    static final double K = 3 / (8 * Math.PI * CATALAN);

    // Points in order of t; start[t] .. start[t + 1] are those of tick t.
    static int[] px, py, pz, start;

    public static void main(String[] args) {
        list();
        check();
        measure();
    }

    /** Is the greatest common divisor of two Gaussian integers a unit? */
    static boolean coprime(long a, long b, long c, long d) {
        while (c != 0 || d != 0) {
            long n = c * c + d * d;
            long re = a * c + b * d, im = b * c - a * d;
            long u = Math.floorDiv(2 * re + n, 2 * n), v = Math.floorDiv(2 * im + n, 2 * n);
            long r = a - (u * c - v * d), s = b - (u * d + v * c);
            a = c; b = d; c = r; d = s;
        }
        return a * a + b * b == 1;
    }

    /** Every pair with no common factor, once per class under multiplication by 1, i, -1, -i. */
    static void list() {
        int m = (int) Math.sqrt(T);
        List<int[]> z = new ArrayList<>();
        for (int a = -m; a <= m; a++) for (int b = -m; b <= m; b++) if (a * a + b * b <= T) z.add(new int[]{a, b});
        List<int[]> found = z.parallelStream().filter(p -> first(p[0], p[1])).flatMap(p -> {
            List<int[]> out = new ArrayList<>();
            int np = p[0] * p[0] + p[1] * p[1];
            for (int[] q : z) {
                int nq = q[0] * q[0] + q[1] * q[1];
                if (np + nq <= T && coprime(p[0], p[1], q[0], q[1])) out.add(point(p[0], p[1], q[0], q[1]));
            }
            return out.stream();
        }).collect(Collectors.toCollection(ArrayList::new));
        found.add(new int[]{0, 0, -1, 1});          // p = 0, q = 1
        found.sort(Comparator.comparingInt(v -> v[3]));
        int n = found.size();
        px = new int[n]; py = new int[n]; pz = new int[n]; start = new int[T + 2];
        for (int i = 0; i < n; i++) {
            int[] v = found.get(i);
            px[i] = v[0]; py[i] = v[1]; pz[i] = v[2];
            start[v[3] + 1]++;
        }
        for (int t = 0; t <= T; t++) start[t + 1] += start[t];
    }

    /** One of the four unit multiples of a nonzero Gaussian integer. */
    static boolean first(int a, int b) { return a > 0 && b >= 0; }

    static int[] point(int a, int b, int c, int d) {
        int np = a * a + b * b, nq = c * c + d * d;
        return new int[]{2 * (a * c + b * d), 2 * (b * c - a * d), np - nq, np + nq};
    }

    static void check() {
        System.out.printf("Points up to t: exact constant 3/(4G) = %.5f%n", 3 / (4 * CATALAN));
        for (int t : new int[]{60, 240, 500, 1000, 2000})
            System.out.printf("  t = %4d  count %8d  count/t^2 %.5f%n", t, start[t + 1], start[t + 1] / (double) t / t);
        Set<List<Integer>> direct = new HashSet<>();
        for (int i = 0; i < start[61]; i++) direct.add(List.of(px[i], py[i], pz[i]));
        System.out.printf("Listed twice up to 60: %d%n", start[61] - direct.size());
        Set<List<Integer>> grown = mediants(60);
        System.out.printf("Mediant rule up to t = 60: %d points, same list: %b%n%n", grown.size(), grown.equals(direct));
    }

    /** The rule as the doc states it: start with two neighbours, join each unused pair of neighbours four ways. */
    static Set<List<Integer>> mediants(int max) {
        Set<List<Integer>> points = new HashSet<>();
        Set<Set<List<Integer>>> used = new HashSet<>();
        Deque<int[][]> todo = new ArrayDeque<>();
        todo.add(new int[][]{{1, 0, 0, 0}, {0, 0, 1, 0}});
        while (!todo.isEmpty()) {
            int[][] e = todo.poll();
            int[] v = e[0], w = e[1];
            List<Integer> a = place(v), b = place(w);
            if (!used.add(Set.of(a, b))) continue;
            points.add(a); points.add(b);
            int[] u = w;
            for (int k = 0; k < 4; k++) {
                int[] s = {v[0] + u[0], v[1] + u[1], v[2] + u[2], v[3] + u[3]};
                if (point(s[0], s[1], s[2], s[3])[3] <= max) {
                    todo.add(new int[][]{v, s});
                    todo.add(new int[][]{w, s});
                }
                u = new int[]{-u[1], u[0], -u[3], u[2]};
            }
        }
        return points;
    }

    static List<Integer> place(int[] v) {
        int[] p = point(v[0], v[1], v[2], v[3]);
        return List.of(p[0], p[1], p[2]);
    }

    /** Arrivals per tick in a ball, and the sum of their offsets from its centre along r and in two directions across. */
    static double[] probe(double[] d, double r, double a) {
        double cx = d[0] * r, cy = d[1] * r, cz = d[2] * r, n = 0, sx = 0, sy = 0, sz = 0;
        int lo = Math.max(0, (int) Math.ceil(r - a)), hi = (int) Math.floor(r + a);
        for (int i = start[lo]; i < start[hi + 1]; i++) {
            double x = px[i] - cx, y = py[i] - cy, z = pz[i] - cz;
            if (x * x + y * y + z * z <= a * a) { n++; sx += x; sy += y; sz += z; }
        }
        double along = sx * d[0] + sy * d[1] + sz * d[2];
        return new double[]{n, along, sx * sx + sy * sy + sz * sz - along * along};
    }

    static void measure() {
        Random rnd = new Random(20261229);
        double[][] dirs = new double[2000][];
        for (int i = 0; i < dirs.length; i++) {
            double x = rnd.nextGaussian(), y = rnd.nextGaussian(), z = rnd.nextGaussian(), s = Math.sqrt(x * x + y * y + z * z);
            dirs[i] = new double[]{x / s, y / s, z / s};
        }
        double[][] simple = {{0, 0, 1}, {1, 0, 0}, {0, 1, 0}, {2 / 3.0, 2 / 3.0, 1 / 3.0}};
        int[] rs = {25, 50, 100, 200, 400, 800, 1600};
        System.out.println("arrivals: mean per tick over 2000 directions. ratio: to k/r. random: spread of points thrown at random.");
        System.out.println("push: unevenness along r over that of k/r (should be +1), +- its standard error. noise: rms per probe, along and sideways, same units.");
        System.out.println("simple: arrivals at (0,0,1), (1,0,0), (0,1,0), (2,2,1)/3");
        for (int c = 0; c < 8; c++) {
            boolean fixed = c < 5;
            String name = fixed ? "a = " + (2 << c) : "a = " + (1 << (c - 5)) + " sqrt(r)";
            System.out.printf("%n%s%n     r       a   arrivals  ratio  spread  random  empty |    push   +-      along  sideways | simple%n", name);
            List<double[]> fit = new ArrayList<>();
            for (int r : rs) {
                double a = fixed ? 2 << c : (1 << (c - 5)) * Math.sqrt(r);
                if (a > r / 2.0) continue;
                double[][] got = Arrays.stream(dirs).parallel().map(d -> probe(d, r, a)).toArray(double[][]::new);
                int m = got.length;
                double mean = 0, sq = 0, empty = 0, along = 0, along2 = 0, side2 = 0;
                for (double[] g : got) {
                    mean += g[0] / m; sq += g[0] * g[0] / m; if (g[0] == 0) empty += 1.0 / m;
                    along += g[1] / m; along2 += g[1] * g[1] / m; side2 += g[2] / 2 / m;
                }
                double sd = Math.sqrt(Math.max(0, sq - mean * mean)), want = K / r * 4 / 3 * Math.PI * a * a * a;
                double pull = -K * 4 * Math.PI * Math.pow(a, 5) / (15.0 * r * r), noise = Math.sqrt(along2 - along * along);
                StringBuilder s = new StringBuilder();
                for (double[] d : simple) s.append(String.format(" %6.0f", probe(d, r, a)[0]));
                System.out.printf("%6d %7.1f %10.3f %6.3f %7.3f %7.3f %6.3f | %7.2f %6.2f %8.1f %8.1f |%s%n", r, a, mean, mean / want, sd / mean,
                        1 / Math.sqrt(mean), empty, along / pull, noise / Math.sqrt(m) / -pull, noise / -pull, Math.sqrt(side2) / -pull, s);
                fit.add(new double[]{Math.log(r), Math.log(mean / (a * a * a)), mean / sd * Math.sqrt(m)});
            }
            double w = 0, x = 0, y = 0, xx = 0, xy = 0;
            for (double[] f : fit) { double q = f[2] * f[2]; w += q; x += q * f[0]; y += q * f[1]; xx += q * f[0] * f[0]; xy += q * f[0] * f[1]; }
            double det = w * xx - x * x;
            System.out.printf("  density falls as r^-p, p = %.3f +- %.3f%n", -(w * xy - x * y) / det, 1.96 * Math.sqrt(w / det));
        }
    }
}
