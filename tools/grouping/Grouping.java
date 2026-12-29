import java.util.*;

/**
 * Zooming out by twos: what blurs and what lies.
 * Run: java Grouping.java > results.txt
 *
 * Expected, written before the first run: "angle only" and "average" report wrong counts once links span many turns, "carried" never does, and the error in the pull of a lump
 * falls as (size / distance)^2.
 */
public class Grouping {
    static final int SIDE = 256, FULL = 12;                    // twelfths of a turn

    static int wrap(int a) { a = Math.floorMod(a, FULL); return a > FULL / 2 ? a - FULL : a; }

    public static void main(String[] args) {
        System.out.println("1. Defects on a " + SIDE + " x " + SIDE + " grid of hands in twelfths of a turn, links of the fine grid nowhere over half a turn. Mean of 20 runs.");
        System.out.println("   Boxes whose count of defects is reported wrong, and the largest error of the count round the whole grid:");
        for (int defects : new int[]{20, 200, 2000}) {
            System.out.printf("%n   %d defects, half + and half -, and 10 more +%n   box side   boxes   with a net count   wrong: angle only   average   carried   |  whole grid: angle only   average   carried%n", defects);
            int levels = 8, runs = 20;
            double[][] wrong = new double[levels + 1][5];
            int[][] outer = new int[levels + 1][3];
            for (int run = 0; run < runs; run++) one(new Random(1000 * defects + run), defects, wrong, outer, runs);
            for (int l = 0; l <= levels; l++) {
                int b = SIDE >> l;
                System.out.printf("   %8d %7d %18.1f %19.1f %9.1f %9.1f   | %23d %9d %9d%n", 1 << l, b * b, wrong[l][0], wrong[l][1], wrong[l][2], wrong[l][3], outer[l][0], outer[l][1], outer[l][2]);
            }
        }
        pull();
    }

    static void one(Random rnd, int defects, double[][] wrong, int[][] outer, int runs) {
        int n = SIDE + 1;
        // defects in the middles of boxes, at most one in each
        int[][] q = new int[SIDE][SIDE];
        List<int[]> all = new ArrayList<>();
        for (int d = 0; d < defects + 10; d++) {
            int x, y;
            do { x = rnd.nextInt(SIDE); y = rnd.nextInt(SIDE); } while (q[x][y] != 0);
            q[x][y] = d < defects / 2 || d >= defects ? 1 : -1;
            all.add(new int[]{x, y, q[x][y]});
        }
        // links: the turn each defect gives, summed; as whole twelfths, with every box closing to exactly its own defect
        int[][] right = new int[SIDE][n], up = new int[n][SIDE];
        int[][] hand = new int[n][n];
        double[][] h = new double[n][n];
        for (int[] d : all) for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) h[x][y] += d[2] * Math.atan2(y - d[1] - 0.5, x - d[0] - 0.5) / (2 * Math.PI) * FULL;
        for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) hand[x][y] = Math.floorMod((int) Math.round(h[x][y]), FULL);
        for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) {
            if (x < SIDE) right[x][y] = wrap(hand[x + 1][y] - hand[x][y]);
            if (y < SIDE) up[x][y] = wrap(hand[x][y + 1] - hand[x][y]);
        }
        // the truth is what the fine links say; where defects crowd, that can differ from what was put in
        int[][] truth = new int[SIDE][SIDE];
        for (int x = 0; x < SIDE; x++) for (int y = 0; y < SIDE; y++) truth[x][y] = (right[x][y] + up[x + 1][y] - right[x][y + 1] - up[x][y]) / FULL;

        int[][] r = right, u = up;
        for (int l = 0, s = 1; s <= SIDE; l++, s *= 2) {
            int b = SIDE / s;
            if (l > 0) {                                        // carried: a coarse link is its two fine links, one after the other
                int[][] r2 = new int[b][b + 1], u2 = new int[b + 1][b];
                for (int x = 0; x < b; x++) for (int y = 0; y <= b; y++) r2[x][y] = r[2 * x][2 * y] + r[2 * x + 1][2 * y];
                for (int x = 0; x <= b; x++) for (int y = 0; y < b; y++) u2[x][y] = u[2 * x][2 * y] + u[2 * x][2 * y + 1];
                r = r2; u = u2;
            }
            int[][] mean = new int[b + 1][b + 1], angle = new int[b + 1][b + 1];
            for (int x = 0; x <= b; x++) for (int y = 0; y <= b; y++) {
                angle[x][y] = hand[x * s][y * s];
                double c = 0, i = 0;                             // average: the mean direction of the hands within half a box
                for (int dx = -s / 2; dx <= s / 2; dx++) for (int dy = -s / 2; dy <= s / 2; dy++) {
                    int px = x * s + dx, py = y * s + dy;
                    if (px < 0 || py < 0 || px >= n || py >= n) continue;
                    double t = hand[px][py] * 2 * Math.PI / FULL; c += Math.cos(t); i += Math.sin(t);
                }
                mean[x][y] = Math.floorMod((int) Math.round(Math.atan2(i, c) / (2 * Math.PI) * FULL), FULL);
            }
            int[] sum = new int[4];
            for (int x = 0; x < b; x++) for (int y = 0; y < b; y++) {
                int t = 0;
                for (int i = x * s; i < (x + 1) * s; i++) for (int j = y * s; j < (y + 1) * s; j++) t += truth[i][j];
                int a = round(angle, x, y), m = round(mean, x, y), c = (r[x][y] + u[x + 1][y] - r[x][y + 1] - u[x][y]) / FULL;
                if (t != 0) wrong[l][0] += 1.0 / runs;
                if (a != t) wrong[l][1] += 1.0 / runs;
                if (m != t) wrong[l][2] += 1.0 / runs;
                if (c != t) wrong[l][3] += 1.0 / runs;
                sum[0] += t; sum[1] += a; sum[2] += m; sum[3] += c;
            }
            for (int k = 0; k < 3; k++) outer[l][k] = Math.max(outer[l][k], Math.abs(sum[k + 1] - sum[0]));
        }
    }
    static int round(int[][] h, int x, int y) {
        return (wrap(h[x + 1][y] - h[x][y]) + wrap(h[x + 1][y + 1] - h[x + 1][y]) + wrap(h[x][y + 1] - h[x + 1][y + 1]) + wrap(h[x][y] - h[x][y + 1])) / FULL;
    }

    static void pull() {
        System.out.println("\n2. A lump of 200 atoms as one node of weight 200 at their average place. Error of its pull, rms over 200 lumps and directions, as a share of the pull:");
        System.out.println("   distance / radius      error   error x (distance / radius)^2");
        Random rnd = new Random(5);
        for (int d : new int[]{2, 4, 8, 16, 32, 64}) {
            double e2 = 0;
            for (int k = 0; k < 200; k++) {
                double[][] at = new double[200][];
                double[] mid = new double[3], f = new double[3], v = dir(rnd);
                for (int i = 0; i < 200; i++) { double[] w = dir(rnd); double r = Math.cbrt(rnd.nextDouble()); at[i] = new double[]{w[0] * r, w[1] * r, w[2] * r * 0.5}; for (int c = 0; c < 3; c++) mid[c] += at[i][c] / 200; }
                for (double[] a : at) add(f, a, v, d, 1);
                double size = Math.sqrt(f[0] * f[0] + f[1] * f[1] + f[2] * f[2]);
                add(f, mid, v, d, -200);
                e2 += (f[0] * f[0] + f[1] * f[1] + f[2] * f[2]) / size / size / 200;
            }
            System.out.printf("   %17d %10.2e   %.3f%n", d, Math.sqrt(e2), Math.sqrt(e2) * d * d);
        }
    }
    static void add(double[] f, double[] from, double[] v, double d, double w) {
        double x = from[0] - d * v[0], y = from[1] - d * v[1], z = from[2] - d * v[2], r = Math.sqrt(x * x + y * y + z * z);
        f[0] += w * x / (r * r * r); f[1] += w * y / (r * r * r); f[2] += w * z / (r * r * r);
    }
    static double[] dir(Random r) { double x = r.nextGaussian(), y = r.nextGaussian(), z = r.nextGaussian(), s = Math.sqrt(x * x + y * y + z * z); return new double[]{x / s, y / s, z / s}; }
}
