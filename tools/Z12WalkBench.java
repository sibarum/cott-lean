import java.util.*;

/**
 * The Weyl walk of AlgebraicPhysics/Z12Walk.lean, sites in Z[zeta_12], on plane waves.
 *
 * A hop along zeta^j (angle j*pi/6) sends the two halves of the spin along the same angle to x +- zeta^j; on a plane
 * wave it is cos(th) - i sin(th) n_j.sigma, th the wave's phase across the hop. A plane wave on the rank-4 lattice has
 * a momentum k in the physical view and k' in the perpendicular view (zeta -> zeta^5), and the phase across zeta^j is
 * k.e^{i j pi/6} + k'.e^{i 5 j pi/6}. A tick is the six hops in an order, then the same six reversed (palindromic).
 *
 * Part 1: physical dispersion against the Weyl cone 6|k|, its spread over direction, for the sequential order
 *         and the order pairing orthogonal axes, beside the square-lattice walk at the same quasi-energy.
 * Part 2: perpendicular momentum alone: eps ~ k'^3 massless, eps - mu ~ k'^6 with a mass coin in the middle.
 * Part 3: the zero set on the 4-torus (generator phases of 1, zeta, zeta^2, zeta^3), and at the quarter-period
 *         zeros, how much of the cone lies in each view.
 *
 * Run: java tools/Z12WalkBench.java
 */
public class Z12WalkBench {
  static double[] mul(double[] a, double[] b) {
    double[] c = new double[8];
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
      double re = 0, im = 0;
      for (int k = 0; k < 2; k++) {
        double ar = a[(i * 2 + k) * 2], ai = a[(i * 2 + k) * 2 + 1], br = b[(k * 2 + j) * 2], bi = b[(k * 2 + j) * 2 + 1];
        re += ar * br - ai * bi; im += ar * bi + ai * br;
      }
      c[(i * 2 + j) * 2] = re; c[(i * 2 + j) * 2 + 1] = im;
    }
    return c;
  }
  static double[] hop(double alpha, double th) {
    double c = Math.cos(th), s = Math.sin(th), ca = Math.cos(alpha), sa = Math.sin(alpha);
    return new double[]{c, 0, -s * sa, -s * ca, s * sa, -s * ca, c, 0};
  }
  static double[] mass(double mu) { return new double[]{Math.cos(mu), -Math.sin(mu), 0, 0, 0, 0, Math.cos(mu), Math.sin(mu)}; }
  static double eps(double[] U) { return Math.acos(Math.max(-1, Math.min(1, (U[0] + U[6]) / 2))); }

  static int[] ord = {0, 1, 2, 3, 4, 5};
  static double[] tick(double[] th, double mu) {
    double[] U = {1, 0, 0, 0, 0, 0, 1, 0};
    for (int j : ord) U = mul(U, hop(Math.PI * j / 6, th[j]));
    if (mu != 0) U = mul(U, mass(mu));
    for (int q = 5; q >= 0; q--) U = mul(U, hop(Math.PI * ord[q] / 6, th[ord[q]]));
    return U;
  }
  static double[] phases(double kx, double ky, double px, double py) {
    double[] t = new double[6];
    for (int j = 0; j < 6; j++) {
      double a = Math.PI * j / 6, b = 5 * Math.PI * j / 6;
      t[j] = kx * Math.cos(a) + ky * Math.sin(a) + px * Math.cos(b) + py * Math.sin(b);
    }
    return t;
  }
  static double[] torus(double p0, double p1, double p2, double p3) { return new double[]{p0, p1, p2, p3, p2 - p0, p3 - p1}; }
  static double square(double kx, double ky) {
    double[] U = mul(mul(hop(0, kx), hop(Math.PI / 2, ky)), mul(hop(Math.PI / 2, ky), hop(0, kx)));
    return eps(U);
  }
  static double[] spread(double k) {
    double mn = 9, mx = -9, mn2 = 9, mx2 = -9;
    for (int t = 0; t < 720; t++) {
      double f = Math.toRadians(t * 0.5);
      double e = eps(tick(phases(k * Math.cos(f), k * Math.sin(f), 0, 0), 0)) / (6 * k) - 1;
      mn = Math.min(mn, e); mx = Math.max(mx, e);
      double e2 = square(3 * k * Math.cos(f), 3 * k * Math.sin(f)) / (6 * k) - 1;
      mn2 = Math.min(mn2, e2); mx2 = Math.max(mx2, e2);
    }
    return new double[]{mn, mx, mn2, mx2};
  }

  public static void main(String[] args) {
    int[][] orders = {{0, 1, 2, 3, 4, 5}, {0, 3, 4, 1, 2, 5}};
    System.out.println("Part 1: physical dispersion, eps/(6k) - 1 over direction (square lattice at the same eps)");
    for (int[] o : orders) {
      ord = o;
      System.out.println("order " + Arrays.toString(o));
      for (double k : new double[]{0.025, 0.05, 0.1, 0.2}) {
        double[] s = spread(k);
        System.out.printf("  k = %.3f  Z12 [%+.3e, %+.3e] spread %.2e   square [%+.3e, %+.3e] spread %.2e%n",
            k, s[0], s[1], s[1] - s[0], s[2], s[3], s[3] - s[2]);
      }
    }
    ord = orders[1];
    System.out.println("Part 2: perpendicular momentum alone (paired order)");
    for (double k : new double[]{0.01, 0.02, 0.05, 0.1, 0.2}) {
      double mx = 0, mn = 9, mxm = -9;
      for (int t = 0; t < 360; t++) {
        double f = Math.toRadians(t);
        double e = eps(tick(phases(0, 0, k * Math.cos(f), k * Math.sin(f)), 0));
        mx = Math.max(mx, e); mn = Math.min(mn, e);
        mxm = Math.max(mxm, eps(tick(phases(0, 0, k * Math.cos(f), k * Math.sin(f)), 0.1)) - 0.1);
      }
      System.out.printf("  k' = %.2f  massless eps/k'^3 in [%.4f, %.4f]   mu = 0.1: max (eps - mu)/k'^6 = %.4f%n",
          k, mn / (k * k * k), mx / (k * k * k), mxm / Math.pow(k, 6));
    }
    System.out.println("Part 3: zeros on the 4-torus");
    double h = 1e-6;
    for (int[] o : orders) {
      ord = o;
      int n = 48, zeros = 0, off = 0;
      for (int i0 = 0; i0 < n; i0++) for (int i1 = 0; i1 < n; i1++) for (int i2 = 0; i2 < n; i2++) for (int i3 = 0; i3 < n; i3++) {
        if (eps(tick(torus(2 * Math.PI * i0 / n, 2 * Math.PI * i1 / n, 2 * Math.PI * i2 / n, 2 * Math.PI * i3 / n), 0)) < 1e-9) {
          zeros++;
          if (i0 % 12 != 0 || i1 % 12 != 0 || i2 % 12 != 0 || i3 % 12 != 0) off++;
        }
      }
      Map<String, Integer> cls = new TreeMap<>();
      for (int i0 = 0; i0 < 4; i0++) for (int i1 = 0; i1 < 4; i1++) for (int i2 = 0; i2 < 4; i2++) for (int i3 = 0; i3 < 4; i3++) {
        double[] P = {Math.PI / 2 * i0, Math.PI / 2 * i1, Math.PI / 2 * i2, Math.PI / 2 * i3};
        if (eps(tick(torus(P[0], P[1], P[2], P[3]), 0)) > 1e-9) continue;
        double phys = 0, perp = 0;
        for (int c = 0; c < 4; c++) {
          double[] q = new double[4];
          for (int m = 0; m < 4; m++) {
            double al = Math.PI * m / 6, be = 5 * Math.PI * m / 6;
            double kx = c == 0 ? h : 0, ky = c == 1 ? h : 0, px = c == 2 ? h : 0, py = c == 3 ? h : 0;
            q[m] = P[m] + kx * Math.cos(al) + ky * Math.sin(al) + px * Math.cos(be) + py * Math.sin(be);
          }
          double v = eps(tick(torus(q[0], q[1], q[2], q[3]), 0)) / h;
          if (c < 2) phys += v * v; else perp += v * v;
        }
        cls.merge(String.format("speed phys %.3f perp %.3f", Math.sqrt(phys / 2), Math.sqrt(perp / 2)), 1, Integer::sum);
      }
      System.out.println("order " + Arrays.toString(o) + ": " + zeros + " zeros on the 48^4 grid, " + off
          + " off the quarter-period points (zero lines)");
      System.out.println("  quarter-period zeros by rms speed in each view: " + cls);
    }
  }
}
