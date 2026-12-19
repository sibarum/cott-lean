import java.util.*;

/**
 * Rung 1 of the baseline (AlgebraicPhysics/docs/baseline.md): the 3 + 1D Weyl walk of AlgebraicPhysics/WeylWalk.lean
 * against the continuum Weyl equation, at the same size and duration. Not part of any library.
 *
 * Part 1 is exact, in Gaussian integers (long): from one site, the walk multiplies Σ|ψ|² by exactly 64 per tick
 * (total_weyl), stays within t sites along every axis (light_cone), and moves every coordinate by exactly one site
 * per tick, so it lives on the body-centred cubic lattice of the eight neighbours (±1, ±1, ±1). The Dirac walk, both
 * chiralities and the mass coin, multiplies it by exactly 64(n² + m²) (total_dirac).
 *
 * Part 2 is floating point. (a) The dispersion cos ω = c_x c_y c_z + s_x s_y s_z (weyl_dispersion) against the
 * continuum ω = |k|, along three directions and both senses. (b) A wave packet run through the walk and through the
 * continuum evolution exp(i·t·k·σ) on the same L³ Fourier modes, with its overlap and mean position.
 *
 *   java tools/WeylWalkBench.java [L] [ticks] [width]          (defaults 48, 16 and 6; keep ticks below L/3 so the packet does not wrap)
 */
public class WeylWalkBench {

  // ---------- Part 1: exact ----------

  static int L;

  static int idx(int x, int y, int z) { return ((x % L + L) % L) * L * L + ((y % L + L) % L) * L + (z % L + L) % L; }

  static int coord(int i, int j) { return j == 0 ? i / (L * L) : j == 1 ? (i / L) % L : i % L; }

  /** (1 ± σ_j)·v over ℤ[i], v = {re0, im0, re1, im1}. */
  static long[] proj(int j, int sign, long[] v) {
    long a0 = v[0], b0 = v[1], a1 = v[2], b1 = v[3];
    // σ_j v
    long[] s = switch (j) {
      case 0 -> new long[]{a1, b1, a0, b0};
      case 1 -> new long[]{b1, -a1, -b0, a0};          // [0, -i; i, 0]
      default -> new long[]{a0, b0, -a1, -b1};
    };
    return new long[]{a0 + sign * s[0], b0 + sign * s[1], a1 + sign * s[2], b1 + sign * s[3]};
  }

  /** One axis: (1 + σ_j)ψ(r + e_j) + (1 − σ_j)ψ(r − e_j); right-handed with the shifts exchanged. */
  static long[][] axExact(long[][] psi, int j, boolean right) {
    long[][] out = new long[psi.length][4];
    for (int i = 0; i < psi.length; i++) {
      int[] c = {coord(i, 0), coord(i, 1), coord(i, 2)}, p = c.clone(), m = c.clone();
      p[j]++; m[j]--;
      long[] up = psi[idx(p[0], p[1], p[2])], dn = psi[idx(m[0], m[1], m[2])];
      long[] a = proj(j, 1, right ? dn : up), b = proj(j, -1, right ? up : dn);
      for (int k = 0; k < 4; k++) out[i][k] = Math.addExact(a[k], b[k]);
    }
    return out;
  }

  static long[][] weylExact(long[][] psi, boolean right) {
    if (!right) return axExact(axExact(axExact(psi, 2, false), 1, false), 0, false);
    return axExact(axExact(axExact(psi, 0, true), 1, true), 2, true);
  }

  static long total(long[][] psi) {
    long t = 0;
    for (long[] v : psi) for (long x : v) t = Math.addExact(t, Math.multiplyExact(x, x));
    return t;
  }

  static void exactPart() {
    L = 10;
    int ticks = 4, x0 = 5;
    System.out.printf("Part 1, exact over Z[i] on %d^3 sites, %d ticks, from one site%n", L, ticks);
    long[][] psi = new long[L * L * L][4];
    psi[idx(x0, x0, x0)] = new long[]{2, -1, 1, 3};
    long t0 = total(psi), p = 1;
    boolean norm = true, cone = true, bcc = true;
    for (int t = 1; t <= ticks; t++) {
      psi = weylExact(psi, false);
      p *= 64;
      if (total(psi) != p * t0) norm = false;
      for (int i = 0; i < psi.length; i++) {
        if (psi[i][0] == 0 && psi[i][1] == 0 && psi[i][2] == 0 && psi[i][3] == 0) continue;
        for (int j = 0; j < 3; j++) {
          int d = Math.abs(coord(i, j) - x0);
          if (d > t) cone = false;
          if ((d - t) % 2 != 0) bcc = false;
        }
      }
    }
    System.out.printf("  Weyl walk: total exactly 64^t times the start %s; within t sites on every axis %s; "
        + "every coordinate moved by t mod 2 (BCC) %s%n", norm ? "yes" : "NO", cone ? "yes" : "NO", bcc ? "yes" : "NO");
    // Dirac: both chiralities, then the mass coin [n, i m; i m, n] across them
    for (long[] nm : new long[][]{{1, 0}, {1, 1}, {3, 4}}) {
      long n = nm[0], m = nm[1], s = n * n + m * m;
      long[][] Lf = new long[L * L * L][4], Rf = new long[L * L * L][4];
      Lf[idx(x0, x0, x0)] = new long[]{1, 2, 0, -1};
      Rf[idx(x0 + 1, x0, x0 - 1)] = new long[]{3, 0, 1, 1};
      long d0 = total(Lf) + total(Rf), q = 1;
      boolean ok = true;
      for (int t = 1; t <= 3; t++) {
        long[][] a = weylExact(Lf, false), b = weylExact(Rf, true);
        for (int i = 0; i < a.length; i++) for (int k = 0; k < 4; k += 2) {
          long ar = a[i][k], ai = a[i][k + 1], br = b[i][k], bi = b[i][k + 1];
          // left = n a + i m b, right = i m a + n b
          Lf[i][k] = n * ar - m * bi; Lf[i][k + 1] = n * ai + m * br;
          Rf[i][k] = -m * ai + n * br; Rf[i][k + 1] = m * ar + n * bi;
        }
        q *= 64 * s;
        if (total(Lf) + total(Rf) != q * d0) ok = false;
      }
      System.out.printf("  Dirac walk n = %d, m = %d: total exactly (64(n^2 + m^2))^t times the start, 3 ticks: %s%n",
          n, m, ok ? "yes" : "NO");
    }
  }

  // ---------- Part 2: against the continuum ----------

  static double omegaWalk(double kx, double ky, double kz) {
    double c = Math.cos(kx) * Math.cos(ky) * Math.cos(kz) + Math.sin(kx) * Math.sin(ky) * Math.sin(kz);
    return Math.acos(Math.max(-1, Math.min(1, c)));
  }

  static final double[][] DIRS = {{1, 0, 0}, {1 / Math.sqrt(2), 1 / Math.sqrt(2), 0},
      {1 / Math.sqrt(3), 1 / Math.sqrt(3), 1 / Math.sqrt(3)}};
  static final String[] DIR_NAMES = {"(1,0,0)", "(1,1,0)", "(1,1,1)"};

  static void dispersionPart() {
    System.out.println("\nPart 2a, the dispersion: walk omega against the continuum |k|");
    System.out.println("  |k|    direction  sense  omega walk   |k|      relative difference");
    for (double k : new double[]{0.1, 0.3, 0.6, 1.0})
      for (int d = 0; d < 3; d++) for (int sg : new int[]{1, -1}) {
        double w = omegaWalk(sg * k * DIRS[d][0], sg * k * DIRS[d][1], sg * k * DIRS[d][2]);
        System.out.printf("  %-6.2f %-10s %-6s %-12.6f %-8.4f %+.2e%n", k, DIR_NAMES[d], sg > 0 ? "+" : "-", w, k, (w - k) / k);
      }
  }

  /** Complex spinor field: [site][component][re, im]. */
  static double[][][] axFloat(double[][][] psi, int j) {
    double[][][] out = new double[psi.length][2][2];
    for (int i = 0; i < psi.length; i++) {
      int[] c = {coord(i, 0), coord(i, 1), coord(i, 2)}, p = c.clone(), m = c.clone();
      p[j]++; m[j]--;
      double[][] up = psi[idx(p[0], p[1], p[2])], dn = psi[idx(m[0], m[1], m[2])];
      double[][] a = projF(j, 1, up), b = projF(j, -1, dn);
      for (int s = 0; s < 2; s++) for (int r = 0; r < 2; r++) out[i][s][r] = (a[s][r] + b[s][r]) / 2;
    }
    return out;
  }

  static double[][] projF(int j, int sign, double[][] v) {
    double[][] s = switch (j) {
      case 0 -> new double[][]{v[1], v[0]};
      case 1 -> new double[][]{{v[1][1], -v[1][0]}, {-v[0][1], v[0][0]}};
      default -> new double[][]{v[0], {-v[1][0], -v[1][1]}};
    };
    return new double[][]{{v[0][0] + sign * s[0][0], v[0][1] + sign * s[0][1]},
        {v[1][0] + sign * s[1][0], v[1][1] + sign * s[1][1]}};
  }

  /** In-place DFT along one axis, sign −1 forward, +1 backward (unnormalized). */
  static void dft(double[][][] psi, int axis, int sign) {
    double[] cr = new double[L], ci = new double[L];
    for (int i = 0; i < psi.length; i++) {
      if (coord(i, axis) != 0) continue;
      int[] base = {coord(i, 0), coord(i, 1), coord(i, 2)};
      for (int comp = 0; comp < 2; comp++) {
        double[] re = new double[L], im = new double[L];
        for (int u = 0; u < L; u++) {
          base[axis] = u;
          double[] v = psi[idx(base[0], base[1], base[2])][comp];
          re[u] = v[0]; im[u] = v[1];
        }
        for (int k = 0; k < L; k++) {
          double sr = 0, si = 0;
          for (int u = 0; u < L; u++) {
            double ph = sign * 2 * Math.PI * k * u / L, c = Math.cos(ph), s = Math.sin(ph);
            sr += re[u] * c - im[u] * s;
            si += re[u] * s + im[u] * c;
          }
          cr[k] = sr; ci[k] = si;
        }
        for (int k = 0; k < L; k++) {
          base[axis] = k;
          psi[idx(base[0], base[1], base[2])][comp] = new double[]{cr[k], ci[k]};
        }
      }
    }
  }

  static double kOf(int n) { return 2 * Math.PI * (n <= L / 2 ? n : n - L) / L; }

  /** exp(i t k·σ) on every Fourier mode. */
  static double[][][] continuum(double[][][] init, int t) {
    double[][][] psi = new double[init.length][2][2];
    for (int i = 0; i < init.length; i++) for (int s = 0; s < 2; s++) psi[i][s] = init[i][s].clone();
    for (int a = 0; a < 3; a++) dft(psi, a, -1);
    for (int i = 0; i < psi.length; i++) {
      double kx = kOf(coord(i, 0)), ky = kOf(coord(i, 1)), kz = kOf(coord(i, 2)), K = Math.sqrt(kx * kx + ky * ky + kz * kz);
      double co = Math.cos(t * K), si = K == 0 ? 0 : Math.sin(t * K) / K;
      double[] u = psi[i][0], v = psi[i][1];
      // G = k·σ = [kz, kx - i ky; kx + i ky, -kz]
      double[] gu = {kz * u[0] + kx * v[0] + ky * v[1], kz * u[1] + kx * v[1] - ky * v[0]};
      double[] gv = {kx * u[0] - ky * u[1] - kz * v[0], kx * u[1] + ky * u[0] - kz * v[1]};
      psi[i][0] = new double[]{co * u[0] - si * gu[1], co * u[1] + si * gu[0]};
      psi[i][1] = new double[]{co * v[0] - si * gv[1], co * v[1] + si * gv[0]};
    }
    for (int a = 0; a < 3; a++) dft(psi, a, 1);
    double n = (double) L * L * L;
    for (double[][] v : psi) for (double[] c : v) { c[0] /= n; c[1] /= n; }
    return psi;
  }

  /** A Gaussian packet at the centre with momentum k0, in the spinor with k̂0·σ = +1. */
  static double[][][] packet(double[] k0, double width) {
    double K = Math.sqrt(k0[0] * k0[0] + k0[1] * k0[1] + k0[2] * k0[2]);
    double nx = k0[0] / K, ny = k0[1] / K, nz = k0[2] / K;
    // eigenvector of n·σ with +1: (1 + nz, nx + i ny), normalized
    double[] s0 = {1 + nz, 0}, s1 = {nx, ny};
    double sn = Math.sqrt(s0[0] * s0[0] + s1[0] * s1[0] + s1[1] * s1[1]);
    double[][][] psi = new double[L * L * L][2][2];
    double norm = 0;
    for (int i = 0; i < psi.length; i++) {
      double dx = coord(i, 0) - L / 2.0, dy = coord(i, 1) - L / 2.0, dz = coord(i, 2) - L / 2.0;
      double env = Math.exp(-(dx * dx + dy * dy + dz * dz) / (4 * width * width));
      double ph = k0[0] * coord(i, 0) + k0[1] * coord(i, 1) + k0[2] * coord(i, 2), c = Math.cos(ph), s = Math.sin(ph);
      psi[i][0] = new double[]{env * c * s0[0] / sn, env * s * s0[0] / sn};
      psi[i][1] = new double[]{env * (c * s1[0] - s * s1[1]) / sn, env * (s * s1[0] + c * s1[1]) / sn};
      norm += env * env;
    }
    for (double[][] v : psi) for (double[] c : v) { c[0] /= Math.sqrt(norm); c[1] /= Math.sqrt(norm); }
    return psi;
  }

  static double overlap(double[][][] p, double[][][] q) {
    double re = 0, im = 0;
    for (int i = 0; i < p.length; i++) for (int a = 0; a < 2; a++) {
      re += p[i][a][0] * q[i][a][0] + p[i][a][1] * q[i][a][1];
      im += p[i][a][0] * q[i][a][1] - p[i][a][1] * q[i][a][0];
    }
    return re * re + im * im;
  }

  static double[] meanR(double[][][] p) {
    double[] m = new double[3];
    double w = 0;
    for (int i = 0; i < p.length; i++) {
      double r = 0;
      for (int a = 0; a < 2; a++) r += p[i][a][0] * p[i][a][0] + p[i][a][1] * p[i][a][1];
      for (int j = 0; j < 3; j++) m[j] += r * (coord(i, j) - L / 2.0);
      w += r;
    }
    for (int j = 0; j < 3; j++) m[j] /= w;
    return m;
  }

  static void packetPart(int size, int ticks, double width) {
    L = size;
    System.out.printf("%nPart 2b, a packet on %d^3 sites, width %.0f, %d ticks, against exp(i t k.sigma) on the same modes%n", L, width, ticks);
    System.out.println("  |k0|   direction  sense  overlap    distance walk  distance continuum");
    for (double k : new double[]{0.3, 0.6})
      for (int d = 0; d < 3; d++) for (int sg : new int[]{1, -1}) {
        double[] k0 = {sg * k * DIRS[d][0], sg * k * DIRS[d][1], sg * k * DIRS[d][2]};
        double[][][] init = packet(k0, width), walk = init;
        for (int t = 0; t < ticks; t++) walk = axFloat(axFloat(axFloat(walk, 2), 1), 0);
        double[][][] cont = continuum(init, ticks);
        double[] mw = meanR(walk), mc = meanR(cont);
        System.out.printf("  %-6.2f %-10s %-6s %-10.6f %-14.3f %-10.3f%n", k, DIR_NAMES[d], sg > 0 ? "+" : "-",
            overlap(walk, cont), Math.sqrt(mw[0] * mw[0] + mw[1] * mw[1] + mw[2] * mw[2]),
            Math.sqrt(mc[0] * mc[0] + mc[1] * mc[1] + mc[2] * mc[2]));
      }
  }

  public static void main(String[] args) {
    int size = args.length > 0 ? Integer.parseInt(args[0]) : 48, ticks = args.length > 1 ? Integer.parseInt(args[1]) : 16;
    double width = args.length > 2 ? Double.parseDouble(args[2]) : 6;
    exactPart();
    dispersionPart();
    packetPart(size, ticks, width);
  }
}
