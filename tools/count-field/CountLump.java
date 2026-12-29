import java.util.*;
import java.util.stream.*;

/**
 * What a fixed probe receives from a lump of sources. See LUMP-PROTOCOL.md. Uses the list of points of CountField.java.
 * Run from this folder: javac -d out CountField.java CountLump.java, then java -Xmx6g -cp out CountLump > lump-results.txt
 */
public class CountLump {
    static final int CELL = 16, HALF = CountField.T / CELL + 2, SIDE = 2 * HALF;
    static final int[] NS = {1, 10, 100, 1000}, RS = {100, 200, 400, 800, 1600}, AS = {8, 16, 32};
    static final int DIRS = 500, LUMPS = 3;
    static int[] first;                 // first[c] .. first[c + 1] are the points in cell c
    static int[] x, y, z;

    static int cell(double v) { return (int) Math.floor(v / CELL) + HALF; }

    static void index() {
        int n = CountField.px.length;
        int[] at = new int[n];
        first = new int[SIDE * SIDE * SIDE + 1];
        for (int i = 0; i < n; i++) {
            at[i] = (cell(CountField.px[i]) * SIDE + cell(CountField.py[i])) * SIDE + cell(CountField.pz[i]);
            first[at[i] + 1]++;
        }
        for (int c = 0; c < first.length - 1; c++) first[c + 1] += first[c];
        int[] next = Arrays.copyOf(first, first.length - 1);
        x = new int[n]; y = new int[n]; z = new int[n];
        for (int i = 0; i < n; i++) {
            int k = next[at[i]]++;
            x[k] = CountField.px[i]; y[k] = CountField.py[i]; z[k] = CountField.pz[i];
        }
    }

    /** Points in a ball, and the sum of their offsets from its centre. */
    static void ball(double cx, double cy, double cz, double a, double[] out) {
        double n = 0, sx = 0, sy = 0, sz = 0;
        for (int i = cell(cx - a); i <= cell(cx + a); i++) for (int j = cell(cy - a); j <= cell(cy + a); j++) {
            int row = (i * SIDE + j) * SIDE;
            for (int k = first[row + cell(cz - a)]; k < first[row + cell(cz + a) + 1]; k++) {
                double dx = x[k] - cx, dy = y[k] - cy, dz = z[k] - cz;
                if (dx * dx + dy * dy + dz * dz <= a * a) { n++; sx += dx; sy += dy; sz += dz; }
            }
        }
        out[0] = n; out[1] = sx; out[2] = sy; out[3] = sz;
    }

    static double[] unit(Random rnd, int n) {
        double[] v = new double[n];
        double s = 0;
        for (int i = 0; i < n; i++) { v[i] = rnd.nextGaussian(); s += v[i] * v[i]; }
        for (int i = 0; i < n; i++) v[i] /= Math.sqrt(s);
        return v;
    }

    /** A uniformly random rotation, from a random unit quaternion. */
    static double[] turn(Random rnd) {
        double[] q = unit(rnd, 4);
        double w = q[0], a = q[1], b = q[2], c = q[3];
        return new double[]{1 - 2 * (b * b + c * c), 2 * (a * b - c * w), 2 * (a * c + b * w), 2 * (a * b + c * w), 1 - 2 * (a * a + c * c), 2 * (b * c - a * w),
                2 * (a * c - b * w), 2 * (b * c + a * w), 1 - 2 * (a * a + b * b)};
    }

    /** One probe against the first 1, 10, 100, 1000 atoms: arrivals, offset sum along d, and squared offset sum across d. */
    static double[][] probe(double[][] place, double[][] turned, double[] d, double r, double a) {
        double[][] res = new double[NS.length][];
        double[] s = new double[4], g = new double[4];
        int stage = 0;
        for (int i = 0; i < place.length; i++) {
            double cx = d[0] * r - place[i][0], cy = d[1] * r - place[i][1], cz = d[2] * r - place[i][2];
            double[] m = turned[i];
            // the probe as seen by the atom: the transpose of its turn
            ball(m[0] * cx + m[3] * cy + m[6] * cz, m[1] * cx + m[4] * cy + m[7] * cz, m[2] * cx + m[5] * cy + m[8] * cz, a, g);
            s[0] += g[0];
            s[1] += m[0] * g[1] + m[1] * g[2] + m[2] * g[3];
            s[2] += m[3] * g[1] + m[4] * g[2] + m[5] * g[3];
            s[3] += m[6] * g[1] + m[7] * g[2] + m[8] * g[3];
            if (i + 1 == NS[stage]) {
                double along = s[1] * d[0] + s[2] * d[1] + s[3] * d[2];
                res[stage++] = new double[]{s[0], along, s[1] * s[1] + s[2] * s[2] + s[3] * s[3] - along * along};
            }
        }
        return res;
    }

    public static void main(String[] args) {
        CountField.list();
        index();
        System.out.println("ratio: mean arrivals over N k/r. spread: over 500 directions, mean of 3 lumps. root: spread times sqrt(N), steady if atoms average out.");
        System.out.println("worst: largest distance from the mean, as a share of it. push: along r over that of N k/r (should be 1). noise: its rms per probe, same units.");
        int most = NS[NS.length - 1];
        String[] names = {"turned, radius 10", "lined up, radius 10", "lined up, radius 40"};
        for (int kind = 0; kind < 3; kind++) {
            double size = kind == 2 ? 40 : 10;
            double[][][] place = new double[LUMPS][most][], turned = new double[LUMPS][most][];
            for (int l = 0; l < LUMPS; l++) {
                Random rnd = new Random(100 + l);
                for (int i = 0; i < most; i++) {
                    double[] u = unit(rnd, 3);
                    double q = size * Math.cbrt(rnd.nextDouble());
                    place[l][i] = new double[]{u[0] * q, u[1] * q, u[2] * q};
                    double[] t = turn(rnd);
                    turned[l][i] = kind == 0 ? t : new double[]{1, 0, 0, 0, 1, 0, 0, 0, 1};
                }
            }
            for (int a : AS) {
                System.out.printf("%n%s, probe %d%n     r      N  ratio  spread    root   worst |   push    noise%n", names[kind], a);
                double[] lr = new double[RS.length], lm = new double[RS.length];
                for (int ri = 0; ri < RS.length; ri++) {
                    int r = RS[ri];
                    double[][] sum = new double[NS.length][6];
                    for (int l = 0; l < LUMPS; l++) {
                        double[][] pl = place[l], tu = turned[l];
                        Random rnd = new Random(7000 + l);
                        double[][] dirs = new double[DIRS][];
                        for (int i = 0; i < DIRS; i++) dirs[i] = unit(rnd, 3);
                        double[][][] got = Arrays.stream(dirs).parallel().map(d -> probe(pl, tu, d, r, a)).toArray(double[][][]::new);
                        for (int s = 0; s < NS.length; s++) {
                            double mean = 0, sq = 0, along = 0, along2 = 0, worst = 0;
                            for (double[][] g : got) {
                                mean += g[s][0] / DIRS; sq += g[s][0] * g[s][0] / DIRS;
                                along += g[s][1] / DIRS; along2 += g[s][1] * g[s][1] / DIRS;
                            }
                            for (double[] [] g : got) worst = Math.max(worst, Math.abs(g[s][0] - mean) / mean);
                            sum[s][0] += mean / LUMPS;
                            sum[s][1] += Math.sqrt(Math.max(0, sq - mean * mean)) / mean / LUMPS;
                            sum[s][2] += worst / LUMPS;
                            sum[s][3] += along / LUMPS;
                            sum[s][4] += Math.sqrt(Math.max(0, along2 - along * along)) / LUMPS;
                        }
                    }
                    for (int s = 0; s < NS.length; s++) {
                        double want = NS[s] * CountField.K / r * 4 / 3 * Math.PI * a * a * a, pull = NS[s] * CountField.K * 4 * Math.PI * Math.pow(a, 5) / (15.0 * r * r);
                        System.out.printf("%6d %6d %6.3f %7.4f %7.3f %7.3f | %6.2f %8.3f%n", r, NS[s], sum[s][0] / want, sum[s][1], sum[s][1] * Math.sqrt(NS[s]),
                                sum[s][2], -sum[s][3] / pull, sum[s][4] / pull);
                    }
                    lr[ri] = Math.log(r); lm[ri] = Math.log(sum[NS.length - 1][0]);
                }
                double mx = Arrays.stream(lr).average().orElse(0), my = Arrays.stream(lm).average().orElse(0), xy = 0, xx = 0;
                for (int i = 0; i < lr.length; i++) { xy += (lr[i] - mx) * (lm[i] - my); xx += (lr[i] - mx) * (lr[i] - mx); }
                System.out.printf("  1000 atoms: falls as r^-p, p = %.3f%n", -xy / xx);
            }
        }
    }
}
