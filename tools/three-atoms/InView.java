import java.util.*;

/**
 * The two ways of closing the loops again, now with a fixed number of atoms in view. Least change is solved by descent, not from a formula.
 * Run: java InView.java > in-view.txt
 */
public class InView {
    static double[] pull(double[] to, double[] from) {
        double x = from[0] - to[0], y = from[1] - to[1], z = from[2] - to[2], r = Math.sqrt(x * x + y * y + z * z);
        return new double[]{x / (r * r * r), y / (r * r * r), z / (r * r * r)};
    }
    public static void main(String[] args) {
        System.out.println("A lump of n atoms at the origin (radius 0.01) and one atom at distance 1. The rest of the atoms in view are 1000 to 2000 away.");
        System.out.println("Speeding up of the one atom toward the lump, measured against the average of everything far away, every link with m = 1.");
        System.out.println(" in view      n   atoms move (sum)   least change   ratio   per atom of the lump, least change x atoms in view");
        for (int all : new int[]{51, 101, 201}) for (int n : new int[]{1, 2, 10, 40}) {
            Random rnd = new Random(7);
            double[][] at = new double[all][3];
            for (int i = 0; i < all; i++) {
                double[] d = {rnd.nextGaussian(), rnd.nextGaussian(), rnd.nextGaussian()};
                double s = Math.sqrt(d[0] * d[0] + d[1] * d[1] + d[2] * d[2]), r = i < n ? 0.01 * rnd.nextDouble() : 1000 + 1000 * rnd.nextDouble();
                for (int c = 0; c < 3; c++) at[i][c] = i == n ? (c == 0 ? 1 : 0) : d[c] / s * r;
            }
            double[] sum = new double[all];
            double[][] f = new double[all][all];
            for (int j = 0; j < all; j++) for (int i = 0; i < all; i++) if (i != j) { f[j][i] = pull(at[j], at[i])[0]; sum[j] += f[j][i] / 2; }
            // least change: the a_j that make the sum of (a_j - a_i - pull of i on j)^2 over all links least, one at a time until it stops moving
            double[] a = new double[all];
            double moved = 1;
            for (int t = 0; t < 100000 && moved > 1e-13; t++) {
                moved = 0;
                for (int j = 0; j < all; j++) {
                    double s = 0;
                    for (int i = 0; i < all; i++) if (i != j) s += a[i] + f[j][i];
                    s /= all - 1; moved = Math.max(moved, Math.abs(s - a[j])); a[j] = s;
                }
            }
            double far = 0, farSum = 0;
            for (int i = n + 1; i < all; i++) { far += a[i] / (all - n - 1); farSum += sum[i] / (all - n - 1); }
            double least = -(a[n] - far), move = -(sum[n] - farSum);
            System.out.printf("%8d %6d %18.4f %14.5f %7.4f   %.4f%n", all, n, move, least, least / move, least * all / n);
        }
    }
}
