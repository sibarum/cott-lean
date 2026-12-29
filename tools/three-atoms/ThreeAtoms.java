import java.util.*;
import java.util.stream.*;

/** Three atoms with a link for each pair. See PROTOCOL.md. Run: java ThreeAtoms.java > results.txt */
public class ThreeAtoms {
    static final Random RND = new Random(20261229);

    /** The place, as a product of two pairs: place(u) = both(u, u). */
    static double[] both(double[] u, double[] v) {
        return new double[]{u[0] * v[2] + u[1] * v[3] + v[0] * u[2] + v[1] * u[3], u[1] * v[2] - u[0] * v[3] + v[1] * u[2] - v[0] * u[3],
                u[0] * v[0] + u[1] * v[1] - u[2] * v[2] - u[3] * v[3]};
    }
    static double dot(double[] a, double[] b) { double s = 0; for (int i = 0; i < a.length; i++) s += a[i] * b[i]; return s; }
    static double len(double[] a) { return Math.sqrt(dot(a, a)); }
    static double[] add(double[] a, double k, double[] b) { double[] c = new double[a.length]; for (int i = 0; i < c.length; i++) c[i] = a[i] + k * b[i]; return c; }
    static double[] times(double k, double[] a) { return add(new double[a.length], k, a); }
    static double[] gauss(int n) { double[] v = new double[n]; for (int i = 0; i < n; i++) v[i] = RND.nextGaussian(); return v; }
    static double shared(double[] u, double[] w) { return u[0] * w[1] - u[1] * w[0] + u[2] * w[3] - u[3] * w[2]; }

    /** A pair at a place, with a random hidden turn. */
    static double[] pair(double[] x) {
        double r = len(x), h = RND.nextDouble() * 2 * Math.PI, p = Math.sqrt((r + x[2]) / 2);
        double[] u = {p, 0, x[0] / (2 * p), -x[1] / (2 * p)};
        double c = Math.cos(h), s = Math.sin(h);
        return new double[]{c * u[0] - s * u[1], c * u[1] + s * u[0], c * u[2] - s * u[3], c * u[3] + s * u[2]};
    }
    static double[] product(double[] u, double[] v) {      // u* v, complex
        return new double[]{dot(u, v), shared(u, v)};
    }
    static double[] mul(double[] a, double[] b) { return new double[]{a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]}; }

    static double[] pull(double[] x) { double r = len(x); return times(-1 / (r * r * r), x); }

    public static void main(String[] args) {
        loop(); gap(); lumps(); energy(); passing(); whole(); odd();
    }

    static void loop() {
        double imag = 0, top = -9, formula = 0;
        for (int k = 0; k < 100000; k++) {
            double[] a = gauss(3), b = gauss(3), c = times(-1, add(a, 1, b));
            double[] u = pair(a), v = pair(b), w = pair(c), z = mul(mul(product(u, v), product(v, w)), product(w, u));
            double size = len(a) * len(b) * len(c);
            imag = Math.max(imag, Math.abs(z[1]) / size); top = Math.max(top, z[0] / size);
            double want = 1;
            for (double[][] e : new double[][][]{{a, b}, {b, c}, {c, a}}) want *= Math.cos(Math.acos(Math.max(-1, Math.min(1, dot(e[0], e[1]) / len(e[0]) / len(e[1])))) / 2);
            formula = Math.max(formula, Math.abs(z[0] / size + want));
        }
        System.out.printf("1. Loop round 100000 random triangles, random hidden turns: largest imaginary part %.1e, largest real part %.1e (negative if always minus),%n"
                + "   largest error of minus the product of the cosines of half the turns at the corners %.1e%n%n", imag, top, formula);
    }

    static void gap() {
        System.out.println("2. Links left alone, each stepping in its own w (m = 1 each), starting closed in place and speed. Gap over the mean distance:");
        double[][] equal = {{1, 0, 0}, {-0.5, Math.sqrt(3) / 2, 0}, {-0.5, -Math.sqrt(3) / 2, 0}};
        double[][] iso = {{1, 0, 0}, {-0.5, 2, 0}, {-0.5, -2, 0}}, any = {{1, 0.2, 0}, {-0.3, 1.5, 0.4}, {-0.7, -1.7, -0.4}};
        String[] names = {"equal sides", "two equal sides", "no equal sides"};
        double[][][] all = {equal, iso, any};
        for (int s = 0; s < 3; s++) {
            double sum = 0, big = 0;
            double[] total = new double[3];
            for (double[] x : all[s]) { double[] f = pull(x); total = add(total, 1, f); big += len(f); }
            System.out.printf("   %-16s start of the gap's growth, over the pulls: %.3f%n", names[s], len(total) / big);
        }
        double worst = 0, least = 9; int n = 100000;
        for (int k = 0; k < n; k++) {
            double[] a = gauss(3), b = gauss(3), c = times(-1, add(a, 1, b));
            double g = len(add(add(pull(a), 1, pull(b)), 1, pull(c))) / (len(pull(a)) + len(pull(b)) + len(pull(c)));
            least = Math.min(least, g); worst = Math.max(worst, g);
        }
        System.out.printf("   100000 random triangles: from %.4f to %.4f%n%n", least, worst);
    }

    static void lumps() {
        System.out.println("3. Pull of a lump of N atoms (radius 0.01) on an atom 1 away, over the pull of one atom, every link with m = 1:");
        System.out.println("        N      carry   least change   2N/(N+1)   check by descent");
        for (int n : new int[]{1, 2, 3, 10, 100, 1000}) {
            double[][] at = new double[n + 1][];
            for (int i = 0; i < n; i++) at[i] = times(0.01 / Math.sqrt(3), new double[]{2 * RND.nextDouble() - 1, 2 * RND.nextDouble() - 1, 2 * RND.nextDouble() - 1});
            at[n] = new double[]{1, 0, 0};
            // carry: an atom moves by half of what each of its links does
            double[] far = new double[3];
            for (int i = 0; i < n; i++) far = add(far, 0.5, pull(add(at[n], -1, at[i])));
            // least change: moves a_j that make the sum of |a_j - a_i - pull_ij|^2 least; solved by its normal equations, which for all pairs is an average
            double[] least = times(2.0 / (n + 1), far);
            double err = 0;
            if (n <= 10) {                                     // check the average against a direct descent
                double[][] a = new double[n + 1][3];
                for (int t = 0; t < 4000; t++) for (int j = 0; j <= n; j++) {
                    double[] s = new double[3];
                    for (int i = 0; i <= n; i++) if (i != j) s = add(add(s, 1, a[i]), 1, pull(add(at[j], -1, at[i])));
                    a[j] = times(1.0 / n, s);
                }
                double[] mean = new double[3];
                for (double[] v : a) mean = add(mean, 1.0 / (n + 1), v);
                err = len(add(add(a[n], -1, mean), -1, least));
            }
            System.out.printf("   %6d %10.3f %14.3f %10.3f   %s%n", n, len(far) / 0.5, len(least) / 0.5, 2.0 * n / (n + 1), n <= 10 ? String.format("%.0e", err) : "-");
        }
        System.out.println();
    }

    static void energy() {
        double worst = 0, worstK = 0;
        int bound = 0;
        for (int t = 0; t < 100000; t++) {
            double[] u = gauss(4), w = gauss(4);
            double[] iu = {-u[1], u[0], -u[3], u[2]};
            w = add(w, -dot(w, iu) / dot(iu, iu), iu);          // no part along the shared turn
            double e = RND.nextDouble() * 1.5 - 1.2;             // energy of the link
            double r = dot(u, u), m = dot(w, w) / 2 - e * r;
            if (m <= 0) { t--; continue; }
            if (e < 0) bound++;
            double[] u2 = times(2 * e, u), x = both(u, u), d1 = times(2, both(u, w)), d2 = add(times(2, both(w, w)), 2, both(u, u2));
            double dr = 2 * dot(u, w);
            double[] v = times(1 / (2 * r), d1), a = times(1 / (2 * r), add(times(1 / (2 * r), d2), -dr / (2 * r * r), d1));
            worst = Math.max(worst, len(add(a, -m, pull(x))) / (m / (r * r)));
            worst = Math.max(worst, Math.abs(dot(v, v) / 2 - m / r - e) / (m / r));
            // next = k current - previous, on the exact path
            double q = Math.sqrt(Math.abs(2 * e)), c = e < 0 ? Math.cos(q) : Math.cosh(q), s = e < 0 ? Math.sin(q) / q : Math.sinh(q) / q;
            double[] next = add(times(c, u), s, w), prev = add(times(c, u), -s, w);
            worstK = Math.max(worstK, len(add(add(next, 1, prev), -2 * c, u)) / len(u));
        }
        System.out.printf("4. 100000 links with energy E (%d bound): largest error of the pull m/r^2 and of E %.1e, of next = k current - previous %.1e%n", bound, worst, worstK);
        for (int k : new int[]{2, 1, 0, -1}) System.out.printf("   k = %2d is E = %.4f%n", k, -Math.pow(Math.acos(k / 2.0), 2) / 2);
        System.out.println();
    }

    /** Three atoms of mass 1/2 with carry, from the pair AB at k = 2, C passing. Returns the energies of AB before and after, and the error in the total. */
    static double[] pass(long seed) {
        Random rnd = new Random(seed);
        double[][] x = new double[3][3], v = new double[3][3];
        double[] d = dir(rnd), e = dir(rnd), f = dir(rnd), g = dir(rnd);
        double r = 4, speed = Math.sqrt(2 / r);
        x[0] = times(-r / 2, d); x[1] = times(r / 2, d); v[0] = times(-speed / 2, e); v[1] = times(speed / 2, e);
        x[2] = add(times(12, f), 0, f); v[2] = add(times(-1, f), 0.25, g);
        double start = pairEnergy(x, v), all = total(x, v), t = 0;
        while (t < 400) {
            double near = 1e9;
            for (int i = 0; i < 3; i++) for (int j = 0; j < i; j++) near = Math.min(near, len(add(x[i], -1, x[j])));
            if (near < 1e-3) return null;
            double h = Math.min(0.05, 0.01 * Math.pow(near, 1.5));
            double[][] a = acc(x);
            for (int s = 0; s < 1; s++) {                      // one step of fourth order (Yoshida)
                double c = 1 / (2 - Math.cbrt(2));
                for (double q : new double[]{c, 1 - 2 * c, c}) {
                    for (int i = 0; i < 3; i++) v[i] = add(v[i], q * h / 2, a[i]);
                    for (int i = 0; i < 3; i++) x[i] = add(x[i], q * h, v[i]);
                    a = acc(x);
                    for (int i = 0; i < 3; i++) v[i] = add(v[i], q * h / 2, a[i]);
                }
            }
            t += h;
            double[] mid = times(0.5, add(x[0], 1, x[1]));
            if (len(add(x[2], -1, mid)) > 60) break;
        }
        return new double[]{start, pairEnergy(x, v), Math.abs(total(x, v) - all), len(add(x[2], -1, x[0])) > 40 && len(add(x[2], -1, x[1])) > 40 ? 1 : 0};
    }
    static double[] dir(Random r) { double[] v = {r.nextGaussian(), r.nextGaussian(), r.nextGaussian()}; return times(1 / len(v), v); }
    static double[][] acc(double[][] x) {
        double[][] a = new double[3][3];
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i != j) a[i] = add(a[i], 0.5, pull(add(x[i], -1, x[j])));
        return a;
    }
    static double pairEnergy(double[][] x, double[][] v) { double[] w = add(v[1], -1, v[0]); return dot(w, w) / 2 - 1 / len(add(x[1], -1, x[0])); }
    static double total(double[][] x, double[][] v) {
        double e = 0;
        for (int i = 0; i < 3; i++) { e += dot(v[i], v[i]) / 4; for (int j = 0; j < i; j++) e -= 0.25 / len(add(x[i], -1, x[j])); }
        return e;
    }

    static void passing() {
        int runs = 2000;
        double[][] got = LongStream.range(0, runs).parallel().mapToObj(ThreeAtoms::pass).filter(g -> g != null && g[3] == 1 && g[2] < 1e-6).toArray(double[][]::new);
        long bound = Arrays.stream(got).filter(g -> g[1] < 0).count();
        double low = Arrays.stream(got).mapToDouble(g -> g[1]).min().orElse(0), high = Arrays.stream(got).mapToDouble(g -> g[1]).max().orElse(0);
        double start = Arrays.stream(got).mapToDouble(g -> Math.abs(g[0])).max().orElse(0);
        System.out.printf("5. A third atom passes a pair that starts at k = 2 (|E| < %.0e). %d of %d runs counted (the third atom left, energy kept to 1e-6):%n"
                + "   the pair ends bound (k < 2) in %d, flying apart (k > 2) in %d. E ends between %.3f and %.3f%n%n", start + 1e-15, got.length, runs, bound, got.length - bound, low, high);
    }

    static void whole() {
        int top = 3;
        Map<List<Integer>, List<int[]>> pairs = new HashMap<>();
        List<int[]> units = new ArrayList<>();
        for (int a = -top; a <= top; a++) for (int b = -top; b <= top; b++) for (int c = -top; c <= top; c++) for (int d = -top; d <= top; d++) {
            if (a == 0 && b == 0 && c == 0 && d == 0) continue;
            pairs.computeIfAbsent(at(a, b, c, d), k -> new ArrayList<>()).add(new int[]{a, b, c, d});
            if (Math.max(Math.max(Math.abs(a), Math.abs(b)), Math.max(Math.abs(c), Math.abs(d))) == 1) units.add(new int[]{a, b, c, d});
        }
        // where one step of a link can lead: neighbours w with entries -1, 0, 1
        Map<List<Integer>, Set<List<Integer>>> next = new HashMap<>();
        for (var e : pairs.entrySet()) {
            Set<List<Integer>> s = new HashSet<>();
            int[] u = e.getValue().get(0);                      // the hidden turn of the link turns the steps with it, so one pair will do
            for (int[] w : units) {
                int re = u[0] * w[2] - u[1] * w[3] - u[2] * w[0] + u[3] * w[1], im = u[0] * w[3] + u[1] * w[2] - u[2] * w[1] - u[3] * w[0];
                if (re * re + im * im == 1) s.add(at(u[0] + w[0], u[1] + w[1], u[2] + w[2], u[3] + w[3]));
            }
            next.put(e.getKey(), s);
        }
        List<List<Integer>> places = new ArrayList<>(pairs.keySet());
        long closed = 0, flat = 0, canStep = 0, able = 0;
        for (var a : places) for (var b : places) {
            List<Integer> c = List.of(-a.get(0) - b.get(0), -a.get(1) - b.get(1), -a.get(2) - b.get(2));
            if (!pairs.containsKey(c)) continue;
            closed++;
            long x = (long) a.get(1) * b.get(2) - a.get(2) * b.get(1), y = (long) a.get(2) * b.get(0) - a.get(0) * b.get(2), z = (long) a.get(0) * b.get(1) - a.get(1) * b.get(0);
            if (x == 0 && y == 0 && z == 0) { flat++; continue; }
            Set<List<Integer>> na = next.get(a), nb = next.get(b), nc = next.get(c);
            if (na.isEmpty() || nb.isEmpty() || nc.isEmpty()) continue;
            able++;
            boolean ok = false;
            for (var p : na) { for (var q : nb) if (nc.contains(List.of(-p.get(0) - q.get(0), -p.get(1) - q.get(1), -p.get(2) - q.get(2)))) { ok = true; break; } if (ok) break; }
            if (ok) canStep++;
        }
        System.out.printf("6. Whole numbers, entries up to %d: %d places. Ordered triangles that close: %d, of which %d are flat.%n"
                + "   Of the others, %d have a neighbour step (entries -1, 0, 1) on every link, and %d can take one on all three and still close.%n", top, places.size(), closed, flat, able, canStep);
    }
    
    static List<Integer> at(int a, int b, int c, int d) { return List.of(2 * (a * c + b * d), 2 * (b * c - a * d), a * a + b * b - c * c - d * d); }

    /** Loops whose links are all dots of the count (no common factor): how many close, by number of links. */
    static void odd() {
        for (int top : new int[]{1, 2, 3}) {
            Map<List<Integer>, Long> dots = new HashMap<>();
            for (int a = -top; a <= top; a++) for (int b = -top; b <= top; b++) for (int c = -top; c <= top; c++) for (int d = -top; d <= top; d++)
                if (coprime(a, b, c, d)) dots.put(at(a, b, c, d), 1L);
            Map<List<Integer>, Long> sums = dots;
            StringBuilder s = new StringBuilder();
            for (int n = 2; n <= (top == 3 ? 4 : 5); n++) {
                // loops of n links: sums of n - 1 dots whose opposite is a dot
                long closed = 0;
                for (var e : sums.entrySet()) if (dots.containsKey(List.of(-e.getKey().get(0), -e.getKey().get(1), -e.getKey().get(2)))) closed += e.getValue();
                s.append(String.format("  %d links: %d", n, closed));
                Map<List<Integer>, Long> more = new HashMap<>();
                if (n < (top == 3 ? 4 : 5)) for (var e : sums.entrySet()) for (var f : dots.keySet())
                    more.merge(List.of(e.getKey().get(0) + f.get(0), e.getKey().get(1) + f.get(1), e.getKey().get(2) + f.get(2)), e.getValue(), Long::sum);
                sums = more;
            }
            System.out.printf("%s   entries up to %d, %d dots. Loops that close:%s%n", top == 1 ? "\n7. Only dots of the count on the links\n" : "", top, dots.size(), s);
        }
    }
    static boolean coprime(long a, long b, long c, long d) {
        while (c != 0 || d != 0) {
            long n = c * c + d * d, re = a * c + b * d, im = b * c - a * d;
            long u = Math.floorDiv(2 * re + n, 2 * n), v = Math.floorDiv(2 * im + n, 2 * n), r = a - (u * c - v * d), s = b - (u * d + v * c);
            a = c; b = d; c = r; d = s;
        }
        return a * a + b * b == 1;
    }
}
