import java.util.*;
import java.util.stream.*;

/**
 * Zooming out when the turns are turns in space, whose order matters.
 * Run: java SpaceTurns.java > space-turns.txt
 *
 * Expected, written before the first run:
 *  A. Flat apart from signs: carried as pairs (unit quaternions), the sign of every box is right at any size. Kept as rotations of space, every sign is lost.
 *  B. With a small random turn on every link as well, the sign is right for small boxes and a coin toss once the small turns add up to about a quarter turn.
 *  C. Points where directions wind once round the whole sphere: counted exactly at any size if every face carries the area its directions sweep, and wrong if only corners are kept.
 */
public class SpaceTurns {
    static double[] mul(double[] a, double[] b) {
        return new double[]{a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3], a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
                a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1], a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0]};
    }
    static double[] back(double[] a) { return new double[]{a[0], -a[1], -a[2], -a[3]}; }
    static double[] any(Random r) { double[] q = new double[4]; double s = 0; for (int i = 0; i < 4; i++) { q[i] = r.nextGaussian(); s += q[i] * q[i]; } for (int i = 0; i < 4; i++) q[i] /= Math.sqrt(s); return q; }
    static double[] small(Random r, double e) {
        double x = e * r.nextGaussian() / 2, y = e * r.nextGaussian() / 2, z = e * r.nextGaussian() / 2, t = Math.sqrt(x * x + y * y + z * z), s = t == 0 ? 1 : Math.sin(t) / t;
        return new double[]{Math.cos(t), s * x, s * y, s * z};
    }

    public static void main(String[] args) {
        System.out.println("A and B. Signs on a 128 x 128 grid, one box in ten, every node with its own random orientation. Boxes whose sign is read wrong, in percent, mean of 20 runs.");
        System.out.println("   'bend' is the size of the random turn on every link, in degrees about each axis. 'as rotations' keeps no signs, so a box with a minus is always read wrong.");
        double[] bends = {0, 1, 5, 15};
        System.out.printf("   box side   boxes   with a minus   as rotations %s%n", Arrays.stream(bends).mapToObj(b -> String.format("  carried, bend %2.0f", b)).collect(Collectors.joining()));
        double[][][] got = new double[bends.length][][];
        for (int i = 0; i < bends.length; i++) {
            double e = Math.toRadians(bends[i]);
            got[i] = IntStream.range(0, 20).parallel().mapToObj(run -> signs(new Random(run), e)).reduce(new double[8][3], SpaceTurns::plus);
        }
        for (int l = 0; l < 8; l++) {
            int b = 128 >> l; double all = b * b * 20.0;
            StringBuilder s = new StringBuilder();
            for (double[][] g : got) s.append(String.format("%18.1f", 100 * g[l][1] / all));
            System.out.printf("   %8d %7d %13.1f%% %13.1f%% %s%n", 1 << l, b * b, 100 * got[0][l][0] / all, 100 * got[0][l][2] / all, s);
        }
        points();
    }
    static double[][] plus(double[][] a, double[][] b) { double[][] c = new double[a.length][a[0].length]; for (int i = 0; i < a.length; i++) for (int j = 0; j < a[0].length; j++) c[i][j] = a[i][j] + b[i][j]; return c; }

    /** Per level: boxes with a minus, read wrong when carried, and read wrong from rotations. */
    static double[][] signs(Random rnd, double e) {
        int n = 128;
        double[][][] g = new double[n + 1][n + 1][];
        for (double[][] row : g) for (int y = 0; y <= n; y++) row[y] = any(rnd);
        boolean[][] minus = new boolean[n][n];
        for (boolean[] row : minus) for (int y = 0; y < n; y++) row[y] = rnd.nextInt(10) == 0;
        double[][][] right = new double[n][n + 1][], up = new double[n + 1][n][];
        for (int x = 0; x <= n; x++) for (int y = 0; y <= n; y++) {
            if (y < n) up[x][y] = mul(mul(back(g[x][y]), small(rnd, e)), g[x][y + 1]);
            if (x < n) {
                // a minus sits on a box: flip every link to the right above it
                boolean flip = false;
                for (int k = 0; k < y; k++) flip ^= minus[x][k];
                right[x][y] = mul(mul(back(g[x][y]), small(rnd, e)), g[x + 1][y]);
                if (flip) for (int c = 0; c < 4; c++) right[x][y][c] *= -1;
            }
        }
        double[][] out = new double[8][3];
        for (int l = 0, s = 1; l < 8; l++, s *= 2) {
            int b = n / s;
            if (l > 0) {
                double[][][] r2 = new double[b][b + 1][], u2 = new double[b + 1][b][];
                for (int x = 0; x < b; x++) for (int y = 0; y <= b; y++) r2[x][y] = mul(right[2 * x][2 * y], right[2 * x + 1][2 * y]);
                for (int x = 0; x <= b; x++) for (int y = 0; y < b; y++) u2[x][y] = mul(up[2 * x][2 * y], up[2 * x][2 * y + 1]);
                right = r2; up = u2;
            }
            for (int x = 0; x < b; x++) for (int y = 0; y < b; y++) {
                boolean m = false;
                for (int i = x * s; i < (x + 1) * s; i++) for (int j = y * s; j < (y + 1) * s; j++) m ^= minus[i][j];
                double w = mul(mul(right[x][y], up[x + 1][y]), mul(back(right[x][y + 1]), back(up[x][y])))[0];
                if (m) { out[l][0]++; out[l][2]++; }
                if (w < 0 != m) out[l][1]++;
            }
        }
        return out;
    }

    /** The signed area on the sphere of a triangle of directions, in whole spheres. */
    static double area(double[] a, double[] b, double[] c) {
        double det = a[0] * (b[1] * c[2] - b[2] * c[1]) + a[1] * (b[2] * c[0] - b[0] * c[2]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
        double den = 1 + a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + b[0] * c[0] + b[1] * c[1] + b[2] * c[2] + c[0] * a[0] + c[1] * a[1] + c[2] * a[2];
        return 2 * Math.atan2(det, den) / (4 * Math.PI);
    }
    static double[][][] faces(double[][][][] h, int axis, int b, int s) {     // the face at (x, y, z) across the axis, of box side s
        double[][][] f = new double[b + 1][b + 1][b + 1];
        int[][] e = {{1, 2}, {2, 0}, {0, 1}};
        for (int x = 0; x <= b; x++) for (int y = 0; y <= b; y++) for (int z = 0; z <= b; z++) {
            int[] p = {x, y, z}, q = p.clone(), r = p.clone(), t = p.clone();
            q[e[axis][0]]++; r[e[axis][0]]++; r[e[axis][1]]++; t[e[axis][1]]++;
            if (r[e[axis][0]] > b || r[e[axis][1]] > b) continue;
            double[] a = h[p[0] * s][p[1] * s][p[2] * s], c = h[r[0] * s][r[1] * s][r[2] * s];
            f[x][y][z] = area(a, h[q[0] * s][q[1] * s][q[2] * s], c) + area(a, c, h[t[0] * s][t[1] * s][t[2] * s]);
        }
        return f;
    }
    static void points() {
        int n = 64, runs = 6, levels = 7;
        double[][] sum = IntStream.range(0, runs).parallel().mapToObj(run -> count(new Random(run), n, levels)).reduce(new double[levels][5], SpaceTurns::plus);
        System.out.println("\nC. Directions on a 64 x 64 x 64 grid, those of the field of 20 plus and 20 minus points and 5 more plus, and the balance points between them. Mean of 6 runs.");
        System.out.println("   Boxes whose count of windings round the sphere is wrong:");
        System.out.printf("   box side    boxes   with a net count   corners only   carried on faces   |  whole grid, true count %.1f: corners only   carried%n", sum[0][4] / runs);
        for (int l = 0; l < levels; l++) {
            int b = n >> l;
            System.out.printf("   %8d %8d %18.1f %14.1f %18.1f   | %38.1f %9.1f%n", 1 << l, b * b * b, sum[l][0] / runs, sum[l][1] / runs, sum[l][2] / runs, sum[l][3] / runs, sum[l][4] / runs);
        }
    }
    static double[][] count(Random rnd, int n, int levels) {
        double[][] at = new double[45][];
        for (int i = 0; i < 45; i++) at[i] = new double[]{2 + rnd.nextInt(n - 4) + 0.5, 2 + rnd.nextInt(n - 4) + 0.5, 2 + rnd.nextInt(n - 4) + 0.5, i < 20 || i >= 40 ? 1 : -1};
        double[][][][] h = new double[n + 1][n + 1][n + 1][];
        for (int x = 0; x <= n; x++) for (int y = 0; y <= n; y++) for (int z = 0; z <= n; z++) {
            double a = 0, b = 0, c = 0;
            for (double[] p : at) { double u = x - p[0], v = y - p[1], w = z - p[2], r2 = u * u + v * v + w * w, k = p[3] / (r2 * Math.sqrt(r2)); a += k * u; b += k * v; c += k * w; }
            double s = Math.sqrt(a * a + b * b + c * c);
            h[x][y][z] = new double[]{a / s, b / s, c / s};
        }
        double[][][][] f = {faces(h, 0, n, 1), faces(h, 1, n, 1), faces(h, 2, n, 1)};
        int[][][] truth = new int[n][n][n];
        for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) for (int z = 0; z < n; z++) truth[x][y][z] = box(f, x, y, z);
        double[][] out = new double[levels][5];
        for (int l = 0, s = 1; l < levels; l++, s *= 2) {
            int b = n / s;
            if (l > 0) {                                        // a coarse face is its four fine ones, a coarse truth its eight boxes
                double[][][][] g = new double[3][b + 1][b + 1][b + 1];
                for (int x = 0; x <= b; x++) for (int y = 0; y <= b; y++) for (int z = 0; z <= b; z++) for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
                    if (y < b && z < b) g[0][x][y][z] += f[0][2 * x][2 * y + i][2 * z + j];
                    if (z < b && x < b) g[1][x][y][z] += f[1][2 * x + j][2 * y][2 * z + i];
                    if (x < b && y < b) g[2][x][y][z] += f[2][2 * x + i][2 * y + j][2 * z];
                }
                f = g;
                int[][][] t = new int[b][b][b];
                for (int x = 0; x < 2 * b; x++) for (int y = 0; y < 2 * b; y++) for (int z = 0; z < 2 * b; z++) t[x / 2][y / 2][z / 2] += truth[x][y][z];
                truth = t;
            }
            double[][][][] corners = {faces(h, 0, b, s), faces(h, 1, b, s), faces(h, 2, b, s)};
            for (int x = 0; x < b; x++) for (int y = 0; y < b; y++) for (int z = 0; z < b; z++) {
                int t = truth[x][y][z], c = box(corners, x, y, z), k = box(f, x, y, z);
                if (t != 0) out[l][0]++;
                if (c != t) out[l][1]++;
                if (k != t) out[l][2]++;
                out[l][3] += c; out[l][4] += k;
            }
        }
        return out;
    }
    static int box(double[][][][] f, int x, int y, int z) {
        return (int) Math.round(f[0][x + 1][y][z] - f[0][x][y][z] + f[1][x][y + 1][z] - f[1][x][y][z] + f[2][x][y][z + 1] - f[2][x][y][z]);
    }
}
