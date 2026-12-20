import java.util.*;

/**
 * The Galois-twisted hop on Z[zeta_12] sites (AlgebraicPhysics/TwistWalk.lean, units-and-readings.md).
 *
 * One amplitude psi in Z[zeta_12] per site; the operators are T(a, b): psi -> a psi + b sigma(psi), a, b in the ring,
 * sigma a Galois automorphism, as TessWalk allows the flip. Complexified, psi is its four readings
 * (sigma_1, sigma_5, sigma_7, sigma_11) psi; T(a, b) with sigma = sigma_m keeps the block (sigma_1 psi, sigma_m psi)
 * and acts on it as [[a1, b1], [bm, am]] (a1 = sigma_1 a, ...). The other block is its complex conjugate.
 *
 * Part 0: the hop axes each twist allows. A hop needs a Hermitian traceless A with A^2 scalar. For sigma_5 that is
 *         a = alpha sqrt3, b in Z[omega], axis (b, sqrt3 alpha) / sqrt N, N = |b|^2 + 3 alpha^2.
 * Part 1: the six hops along zeta^j with axes from the scale <= 4 set; first-order velocity map
 *         M = sum_j n_j (x) e_j, e_j = (cos 30j, sin 30j, cos 150j, sin 150j) in (k_x, k_y, k'_x, k'_y).
 *         How many assignments have rank 3, how many are isotropic (M M^T = c I).
 * Part 2: isotropic assignments by the largest scale used. e_i . e_j = 0 for i - j odd, so the even and odd hops
 *         are two hexagons on orthogonal momentum planes and M M^T = G_even + G_odd: meet in the middle.
 * Part 3: every isotropic assignment at the smallest such scale, grouped by speed and inert direction, with or
 *         without a flat zero line along it. Part 4: the non-flat one with the least spread, its best hop order.
 *
 * Run: java tools/TwistWalkBench.java
 */
public class TwistWalkBench {
  static final double S3 = Math.sqrt(3);
  static final double[][] E = new double[6][4];
  static {
    for (int j = 0; j < 6; j++) {
      double a = Math.PI * j / 6, b = 5 * Math.PI * j / 6;
      E[j] = new double[]{Math.cos(a), Math.sin(a), Math.cos(b), Math.sin(b)};
    }
  }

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
  /** cos th - i sin th n.sigma */
  static double[] hop(double[] n, double th) {
    double c = Math.cos(th), s = Math.sin(th);
    return new double[]{c, -s * n[2], -s * n[1], -s * n[0], s * n[1], -s * n[0], c, s * n[2]};
  }
  /** The quasi-energy of an SU(2) tick, from its traceless part (acos of the trace loses half the digits near 0). */
  static double eps(double[] U) {
    double dr = (U[0] - U[6]) / 2, di = (U[1] - U[7]) / 2;
    return Math.atan2(Math.sqrt(dr * dr + di * di + U[2] * U[2] + U[3] * U[3]), (U[0] + U[6]) / 2);
  }

  /** The reading of a + b omega (a, b Gaussian, as {ar, ai, br, bi}) under sigma_m, m in {1, 5, 7, 11}. */
  static double[] read(double[] z, int m) {
    double ang = 2 * Math.PI / 3 * ((m == 1 || m == 7) ? 1 : -1); // omega -> omega or omega^2
    double isg = (m == 1 || m == 5) ? 1 : -1;                     // i -> i or -i
    double ar = z[0], ai = isg * z[1], br = z[2], bi = isg * z[3];
    double c = Math.cos(ang), s = Math.sin(ang);
    return new double[]{ar + br * c - bi * s, ai + br * s + bi * c};
  }

  /** The sigma_5 axes of scale N <= Nmax, as unit vectors; names alongside. */
  static double[][] axes(int Nmax, List<String> names) {
    List<double[]> dl = new ArrayList<>();
    int A = (int) Math.ceil(Math.sqrt(Nmax / 3.0)), B = (int) Math.ceil(Math.sqrt(Nmax * 4 / 3.0)) + 1;
    for (int al = -A; al <= A; al++) for (int x = -B; x <= B; x++) for (int y = -B; y <= B; y++) {
      long N = (long) x * x - (long) x * y + (long) y * y + 3L * al * al;
      if (N == 0 || N > Nmax) continue;
      double br = x - 0.5 * y, bi = S3 / 2 * y, r = Math.sqrt(N);
      double[] n = {br / r, bi / r, S3 * al / r};
      boolean dup = false;
      for (double[] d : dl) if (Math.abs(d[0] - n[0]) + Math.abs(d[1] - n[1]) + Math.abs(d[2] - n[2]) < 1e-9) { dup = true; break; }
      if (!dup) { dl.add(n); names.add(String.format("(%d%+dw, %d)/N%d", x, y, al, N)); }
    }
    return dl.toArray(new double[0][]);
  }

  static double[][] velocity(double[][] nd, int[] a) {
    double[][] M = new double[3][4];
    for (int j = 0; j < 6; j++) for (int r = 0; r < 3; r++) for (int c = 0; c < 4; c++) M[r][c] += nd[a[j]][r] * E[j][c];
    return M;
  }

  /** M M^T of the three hops of one parity (j = 2i + par): {G00, G11, G22, G01, G02, G12}. */
  static double[] gram(double[][] dd, int[] t, int par) {
    double[][] M = new double[3][4];
    for (int i = 0; i < 3; i++) { int j = 2 * i + par; for (int r = 0; r < 3; r++) for (int c = 0; c < 4; c++) M[r][c] += dd[t[i]][r] * E[j][c]; }
    double[] G = new double[6]; int[][] p = {{0, 0}, {1, 1}, {2, 2}, {0, 1}, {0, 2}, {1, 2}};
    for (int q = 0; q < 6; q++) for (int c = 0; c < 4; c++) G[q] += M[p[q][0]][c] * M[p[q][1]][c];
    return G;
  }
  /** What must cancel between the parities: off-diagonals and diagonal differences, times sign. */
  static String key(double[] G, int sg) {
    double[] v = {G[3], G[4], G[5], G[1] - G[0], G[2] - G[0]};
    StringBuilder sb = new StringBuilder();
    for (double x : v) sb.append(Math.round(sg * x * 1e6) + 0L).append(',');
    return sb.toString();
  }

  public static void main(String[] args) {
    System.out.println("Part 0: Hermitian traceless operators T(a, b) read in the twisted block");
    for (int m : new int[]{5, 7, 11}) {
      List<double[]> herm = new ArrayList<>();
      int R = 2;
      for (int a0 = -R; a0 <= R; a0++) for (int a1 = -R; a1 <= R; a1++) for (int a2 = -R; a2 <= R; a2++) for (int a3 = -R; a3 <= R; a3++)
        for (int b0 = -R; b0 <= R; b0++) for (int b1 = -R; b1 <= R; b1++) for (int b2 = -R; b2 <= R; b2++) for (int b3 = -R; b3 <= R; b3++) {
          double[] a = {a0, a1, a2, a3}, b = {b0, b1, b2, b3};
          double[] A1 = read(a, 1), Am = read(a, m), B1 = read(b, 1), Bm = read(b, m);
          boolean h = Math.abs(A1[1]) < 1e-9 && Math.abs(Am[1]) < 1e-9 && Math.abs(A1[0] + Am[0]) < 1e-9
              && Math.abs(B1[0] - Bm[0]) < 1e-9 && Math.abs(B1[1] + Bm[1]) < 1e-9;
          if (h) herm.add(new double[]{B1[0], B1[1], A1[0]});
        }
      System.out.printf("  sigma_%-2d: %3d in the box |coefficient| <= 2, spanning %d real dimensions%n",
          m, herm.size(), rank(herm.toArray(new double[0][]), 3));
    }

    List<String> n4 = new ArrayList<>();
    double[][] d4 = axes(4, n4);
    System.out.println("Part 1: six hops, axes of scale <= 4 (" + d4.length + " directions)");
    int D = d4.length;
    long rank3 = 0, iso = 0;
    int[] idx = new int[6];
    for (idx[0] = 0; idx[0] < D; idx[0]++) for (idx[1] = 0; idx[1] < D; idx[1]++) for (idx[2] = 0; idx[2] < D; idx[2]++)
      for (idx[3] = 0; idx[3] < D; idx[3]++) for (idx[4] = 0; idx[4] < D; idx[4]++) for (idx[5] = 0; idx[5] < D; idx[5]++) {
        double[][] M = velocity(d4, idx);
        double[][] G = new double[3][3];
        for (int r = 0; r < 3; r++) for (int q = 0; q < 3; q++) for (int c = 0; c < 4; c++) G[r][q] += M[r][c] * M[q][c];
        double det = G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1]) - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
            + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0]);
        if (det > 1e-6) {
          rank3++;
          double c = (G[0][0] + G[1][1] + G[2][2]) / 3, off = 0;
          for (int r = 0; r < 3; r++) for (int q = 0; q < 3; q++) off += Math.abs(G[r][q] - (r == q ? c : 0));
          if (off < 1e-9) iso++;
        }
      }
    System.out.printf("  assignments %d, rank 3: %d (%.1f%%), isotropic: %d%n", (long) Math.pow(D, 6), rank3,
        100.0 * rank3 / Math.pow(D, 6), iso);

    System.out.println("Part 2: isotropic assignments by the largest scale used");
    double[][] nd = null; int[] best = null; double bestC = 0; List<String> bestNames = null;
    for (int Nmax : new int[]{4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31, 36, 37, 39, 43, 48, 49}) {
      List<String> nl = new ArrayList<>();
      double[][] dd = axes(Nmax, nl);
      int Dn = dd.length;
      Map<String, List<int[]>> odd = new HashMap<>();
      for (int a = 0; a < Dn; a++) for (int b = 0; b < Dn; b++) for (int c = 0; c < Dn; c++)
        odd.computeIfAbsent(key(gram(dd, new int[]{a, b, c}, 1), -1), z -> new ArrayList<>()).add(new int[]{a, b, c});
      long found = 0; double bc = 0; int[] bt = null; all.clear();
      for (int a = 0; a < Dn; a++) for (int b = 0; b < Dn; b++) for (int c = 0; c < Dn; c++) {
        double[] G = gram(dd, new int[]{a, b, c}, 0);
        List<int[]> l = odd.get(key(G, 1));
        if (l == null) continue;
        for (int[] o : l) {
          double cc = G[0] + gram(dd, o, 1)[0];
          if (cc < 1e-6) continue;
          found++; all.add(new int[]{a, o[0], b, o[1], c, o[2]});
          if (cc > bc + 1e-9) { bc = cc; bt = new int[]{a, o[0], b, o[1], c, o[2]}; }
        }
      }
      System.out.printf("  N <= %2d: %4d directions, %d isotropic assignments%s%n", Nmax, Dn, found,
          bt == null ? "" : String.format(", fastest v^2 = %.4f", bc));
      if (bt != null) { nd = dd; best = bt; bestC = bc; bestNames = nl; break; }
    }
    if (best == null) { System.out.println("  none"); return; }
    StringBuilder sb = new StringBuilder();
    for (int j = 0; j < 6; j++) sb.append("\n    zeta^").append(j).append(": ").append(bestNames.get(best[j]));
    System.out.println("  fastest:" + sb);

    System.out.println("Part 3: every isotropic assignment at that scale, natural order (hops 0..5, then reversed)");
    Map<String, int[]> groups = new TreeMap<>();
    int[] nat = {0, 1, 2, 3, 4, 5};
    int[] pick = null; double ps = 9;
    long flatCount = 0;
    for (int[] a : all) {
      double[][] M = velocity(nd, a);
      double c = 0; for (int q = 0; q < 4; q++) c += M[0][q] * M[0][q];
      double[] u = rowBasis(M)[3];
      int s = 0; while (Math.abs(u[s]) < 1e-6) s++;
      double sg = Math.signum(u[s]);
      boolean flat = eps(tick(nd, a, scale(u, 0.3), nat)) < 1e-12 && eps(tick(nd, a, scale(u, 1.7), nat)) < 1e-12;
      if (flat) flatCount++;
      String key = String.format("v^2 %.2f  inert (%+.3f, %+.3f, %+.3f, %+.3f)", c,
          sg * u[0] + 0.0, sg * u[1] + 0.0, sg * u[2] + 0.0, sg * u[3] + 0.0).replace("-0.000", "+0.000");
      groups.computeIfAbsent(key, z -> new int[1])[0]++;
      // the quotient below is written for the inert direction of sqrt3, (1, 0, -1, 0)
      if (Math.abs(Math.abs(u[0]) - Math.sqrt(0.5)) < 1e-6 && Math.abs(u[1]) < 1e-6) {
        double sp = spread(nd, a, M, 0.1, 200, nat);
        if (sp < ps) { ps = sp; pick = a; }
      }
    }
    for (Map.Entry<String, int[]> e : groups.entrySet()) System.out.printf("  %4d  %s%n", e.getValue()[0], e.getKey());
    System.out.println("  with an exactly flat zero line along the inert direction: " + flatCount + " of " + all.size());

    double[][] M = velocity(nd, pick);
    double c2 = 0; for (int q = 0; q < 4; q++) c2 += M[0][q] * M[0][q];
    double v = 2 * Math.sqrt(c2);
    int[] bo = nat; double bs = spread(nd, pick, M, 0.1, 200, nat);
    for (int[] o : perms(6)) { double s = spread(nd, pick, M, 0.1, 200, o); if (s < bs - 1e-12) { bs = s; bo = o; } }
    System.out.println("Part 4: the assignment with inert direction sqrt3 and the least spread");
    sb = new StringBuilder();
    for (int j = 0; j < 6; j++) sb.append("\n    zeta^").append(j).append(": ").append(bestNames.get(pick[j]));
    System.out.println("  axes:" + sb);
    double[][] basis = rowBasis(M);
    double phys = 0;
    for (int r = 0; r < 3; r++) phys += basis[r][0] * basis[r][0] + basis[r][1] * basis[r][1];
    System.out.printf("  v = %.4f per tick of twelve hops; the 3D subspace holds %.4f of the physical plane and %.4f of"
        + " the perpendicular plane%n", v, phys, 3 - phys);
    for (int[] o : new int[][]{nat, bo}) {
      System.out.println("  order " + Arrays.toString(o) + ", eps/(v k) - 1 over directions in the 3D subspace");
      for (double k : new double[]{0.025, 0.05, 0.1, 0.2}) {
        double[] r = range(nd, pick, M, k, 4000, o);
        System.out.printf("    k = %.3f  [%+.3e, %+.3e], spread %.2e = %.3f k^2%n", k, r[0], r[1], r[1] - r[0], (r[1] - r[0]) / (k * k));
      }
    }
    System.out.println("  cones along the zero line k = t u (hops zeta and zeta^5 see phases +-theta, theta = sqrt(3/2) t):");
    for (int s6 = 0; s6 <= 6; s6++) {
      double th = Math.PI * s6 / 6, t = th / Math.sqrt(1.5), h = 1e-5, mn = 9, mx = -9;
      Random rnd = new Random(2);
      for (int q = 0; q < 2000; q++) {
        double g0 = rnd.nextGaussian(), g1 = rnd.nextGaussian(), g2 = rnd.nextGaussian(), nn = Math.sqrt(g0 * g0 + g1 * g1 + g2 * g2);
        double[] kap = new double[4];
        for (int cc = 0; cc < 4; cc++) kap[cc] = t * basis[3][cc] + h * (g0 * basis[0][cc] + g1 * basis[1][cc] + g2 * basis[2][cc]) / nn;
        double e = eps(tick(nd, pick, kap, bo)) / (v * h);
        mn = Math.min(mn, e); mx = Math.max(mx, e);
      }
      System.out.printf("    theta = %d pi/6: eps = %.1e on the line, speed / v over directions in [%.4f, %.4f]%n", s6,
          eps(tick(nd, pick, scale(basis[3], t), bo)), mn, mx);
    }

    System.out.println("Part 5: the quotient by the line Z sqrt3: sites Z[zeta_12] / Z sqrt3 = Z^3, momenta the slice"
        + " 2 theta_1 = theta_3 (sqrt3 = zeta - zeta^5, zeta^5 = zeta^3 - zeta), natural order");
    Map<String, int[]> census = new TreeMap<>();
    int[] clean = null; int cleanN = 1 << 30;
    for (int[] a : all) {
      double[][] Ma = velocity(nd, a);
      double[] u = rowBasis(Ma)[3];
      if (!(Math.abs(Math.abs(u[0]) - Math.sqrt(0.5)) < 1e-6 && Math.abs(u[1]) < 1e-6)) continue;
      List<double[]> pts = weyl(nd, a, nat, 24);
      int iso2 = 0, line = 0, ch = 0;
      for (double[] p : pts) if (p[4] < 1e-3) line++; else { iso2++; ch += (int) p[3]; }
      census.computeIfAbsent(line > 0 ? "zeros on nodal lines" : "isolated Weyl points only", z -> new int[1])[0]++;
      if (line == 0 && iso2 < cleanN) { cleanN = iso2; clean = a; }
    }
    for (Map.Entry<String, int[]> e : census.entrySet()) System.out.printf("  %4d assignments: %s%n", e.getValue()[0], e.getKey());
    if (clean == null) return;
    sb = new StringBuilder();
    for (int j = 0; j < 6; j++) sb.append("\n    zeta^").append(j).append(": ").append(bestNames.get(clean[j]));
    System.out.println("  fewest isolated Weyl points: " + cleanN + ", axes:" + sb);
    List<double[]> pts = weyl(nd, clean, nat, 48);
    int chir = 0;
    Map<String, int[]> kinds = new TreeMap<>();
    for (double[] p : pts) {
      chir += (int) p[3];
      kinds.computeIfAbsent(String.format("chirality %+d, speeds %.3f %.3f %.3f", (int) p[3], p[4], p[5], p[6]), z -> new int[1])[0]++;
    }
    for (Map.Entry<String, int[]> e : kinds.entrySet()) System.out.printf("    %3d x %s%n", e.getValue()[0], e.getKey());
    System.out.println("  " + pts.size() + " Weyl points on the 3-torus (grid 48), net chirality " + chir);
    double[][] Mc = velocity(nd, clean);
    for (double k : new double[]{0.025, 0.05, 0.1}) {
      double[] r = range(nd, clean, Mc, k, 4000, nat);
      System.out.printf("    origin cone, k = %.3f: eps/(v k) - 1 in [%+.3e, %+.3e], spread %.3f k^2%n", k, r[0], r[1], (r[1] - r[0]) / (k * k));
    }
  }


  /** The vector part d of an SU(2) tick, U = cos - i sin n.sigma, d = sin * n. */
  static double[] dvec(double[] U) { return new double[]{-U[3], -U[2], (U[7] - U[1]) / 2}; }

  static double[] tickTh(double[][] nd, int[] a, double[] th, int[] ord) {
    double[] U = {1, 0, 0, 0, 0, 0, 1, 0};
    for (int j : ord) U = mul(U, hop(nd[a[j]], th[j]));
    for (int q = 5; q >= 0; q--) U = mul(U, hop(nd[a[ord[q]]], th[ord[q]]));
    return U;
  }
  /** Hop phases on the quotient's 3-torus: theta_3 = 2 theta_1, theta_4 = theta_2 - theta_0, theta_5 = theta_3 - theta_1. */
  static double[] slice(double t0, double t1, double t2) { return new double[]{t0, t1, t2, 2 * t1, t2 - t0, t1}; }
  static double[] dAt(double[][] nd, int[] a, int[] o, double[] p) { return dvec(tickTh(nd, a, slice(p[0], p[1], p[2]), o)); }

  /** Zeros of d on the 3-torus: local minima of |d| on a grid, refined by Newton; chirality = sign det of the Jacobian. */
  static List<double[]> weyl(double[][] nd, int[] a, int[] o, int n) {
    double[][][] g = new double[n][n][n];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int k = 0; k < n; k++) {
      double[] d = dAt(nd, a, o, new double[]{2 * Math.PI * i / n, 2 * Math.PI * j / n, 2 * Math.PI * k / n});
      g[i][j][k] = Math.sqrt(d[0] * d[0] + d[1] * d[1] + d[2] * d[2]);
    }
    List<double[]> out = new ArrayList<>();
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int k = 0; k < n; k++) {
      boolean min = g[i][j][k] < 0.6;
      for (int di = -1; di <= 1 && min; di++) for (int dj = -1; dj <= 1 && min; dj++) for (int dk = -1; dk <= 1 && min; dk++)
        if ((di | dj | dk) != 0 && g[(i + di + n) % n][(j + dj + n) % n][(k + dk + n) % n] < g[i][j][k]) min = false;
      if (!min) continue;
      double[] p = {2 * Math.PI * i / n, 2 * Math.PI * j / n, 2 * Math.PI * k / n};
      double[][] J = null;
      for (int it = 0; it < 60; it++) {
        double[] d = dAt(nd, a, o, p);
        J = jac(nd, a, o, p);
        double[] step = solve(J, d);
        if (step == null) break;
        for (int c = 0; c < 3; c++) p[c] -= step[c];
      }
      double[] d = dAt(nd, a, o, p);
      if (Math.sqrt(d[0] * d[0] + d[1] * d[1] + d[2] * d[2]) > 1e-10) continue;
      for (int c = 0; c < 3; c++) p[c] = ((p[c] % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI);
      boolean dup = false;
      for (double[] q : out) {
        double dd = 0;
        for (int c = 0; c < 3; c++) { double x = Math.abs(q[c] - p[c]); dd += Math.min(x, 2 * Math.PI - x); }
        if (dd < 1e-6) dup = true;
      }
      if (dup) continue;
      J = jac(nd, a, o, p);
      double det = J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1]) - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
          + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0]);
      double[] sv = singular(J);
      out.add(new double[]{p[0], p[1], p[2], Math.signum(det), sv[0], sv[1], sv[2]});
    }
    return out;
  }
  static double[][] jac(double[][] nd, int[] a, int[] o, double[] p) {
    double h = 1e-6;
    double[][] J = new double[3][3];
    for (int c = 0; c < 3; c++) {
      double[] pp = p.clone(), pm = p.clone(); pp[c] += h; pm[c] -= h;
      double[] dp = dAt(nd, a, o, pp), dm = dAt(nd, a, o, pm);
      for (int r = 0; r < 3; r++) J[r][c] = (dp[r] - dm[r]) / (2 * h);
    }
    return J;
  }
  static double[] solve(double[][] J, double[] b) {
    double det = J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1]) - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
        + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0]);
    if (Math.abs(det) < 1e-14) return null;
    double[] x = new double[3];
    for (int c = 0; c < 3; c++) {
      double[][] m = new double[3][3];
      for (int r = 0; r < 3; r++) for (int q = 0; q < 3; q++) m[r][q] = q == c ? b[r] : J[r][q];
      x[c] = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
          + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) / det;
    }
    return x;
  }
  /** Singular values of a 3x3, from the eigenvalues of J^T J by Jacobi rotations. */
  static double[] singular(double[][] J) {
    double[][] A = new double[3][3];
    for (int r = 0; r < 3; r++) for (int q = 0; q < 3; q++) for (int c = 0; c < 3; c++) A[r][q] += J[c][r] * J[c][q];
    for (int sweep = 0; sweep < 50; sweep++) for (int p = 0; p < 3; p++) for (int q = p + 1; q < 3; q++) {
      if (Math.abs(A[p][q]) < 1e-15) continue;
      double th = 0.5 * Math.atan2(2 * A[p][q], A[q][q] - A[p][p]), c = Math.cos(th), s = Math.sin(th);
      for (int k = 0; k < 3; k++) { double x = A[k][p], y = A[k][q]; A[k][p] = c * x - s * y; A[k][q] = s * x + c * y; }
      for (int k = 0; k < 3; k++) { double x = A[p][k], y = A[q][k]; A[p][k] = c * x - s * y; A[q][k] = s * x + c * y; }
    }
    double[] e = {Math.sqrt(Math.max(0, A[0][0])), Math.sqrt(Math.max(0, A[1][1])), Math.sqrt(Math.max(0, A[2][2]))};
    Arrays.sort(e);
    return e;
  }

  static List<int[]> all = new ArrayList<>();

  static double[] scale(double[] u, double k) { double[] r = new double[4]; for (int c = 0; c < 4; c++) r[c] = k * u[c]; return r; }

  static double[] range(double[][] nd, int[] a, double[][] M, double k, int n, int[] ord) {
    double[][] basis = rowBasis(M);
    double c = 0; for (int q = 0; q < 4; q++) c += M[0][q] * M[0][q];
    double v = 2 * Math.sqrt(c), mn = 9, mx = -9;
    Random rnd = new Random(1);
    for (int t = 0; t < n; t++) {
      double g0 = rnd.nextGaussian(), g1 = rnd.nextGaussian(), g2 = rnd.nextGaussian(), nn = Math.sqrt(g0 * g0 + g1 * g1 + g2 * g2);
      double[] kap = new double[4];
      for (int q = 0; q < 4; q++) kap[q] = k * (g0 * basis[0][q] + g1 * basis[1][q] + g2 * basis[2][q]) / nn;
      double e = eps(tick(nd, a, kap, ord)) / (v * k) - 1;
      mn = Math.min(mn, e); mx = Math.max(mx, e);
    }
    return new double[]{mn, mx};
  }
  static double spread(double[][] nd, int[] a, double[][] M, double k, int n, int[] ord) {
    double[] r = range(nd, a, M, k, n, ord); return r[1] - r[0];
  }
  static List<int[]> perms(int n) {
    List<int[]> out = new ArrayList<>();
    permute(new int[]{0, 1, 2, 3, 4, 5}, 0, out);
    return out;
  }
  static void permute(int[] p, int i, List<int[]> out) {
    if (i == p.length) { out.add(p.clone()); return; }
    for (int j = i; j < p.length; j++) { int t = p[i]; p[i] = p[j]; p[j] = t; permute(p, i + 1, out); t = p[i]; p[i] = p[j]; p[j] = t; }
  }

  static double[] tick(double[][] nd, int[] a, double[] kap, int[] ord) {
    double[] U = {1, 0, 0, 0, 0, 0, 1, 0};
    double[] th = new double[6];
    for (int j = 0; j < 6; j++) for (int c = 0; c < 4; c++) th[j] += E[j][c] * kap[c];
    for (int j : ord) U = mul(U, hop(nd[a[j]], th[j]));
    for (int q = 5; q >= 0; q--) U = mul(U, hop(nd[a[ord[q]]], th[ord[q]]));
    return U;
  }

  static int rank(double[][] rows, int n) {
    double[][] m = new double[rows.length][];
    for (int i = 0; i < rows.length; i++) m[i] = rows[i].clone();
    int r = 0;
    for (int c = 0; c < n && r < m.length; c++) {
      int p = -1; double bv = 1e-9;
      for (int i = r; i < m.length; i++) if (Math.abs(m[i][c]) > bv) { bv = Math.abs(m[i][c]); p = i; }
      if (p < 0) continue;
      double[] t = m[p]; m[p] = m[r]; m[r] = t;
      for (int i = 0; i < m.length; i++) if (i != r) {
        double f = m[i][c] / m[r][c];
        for (int q = 0; q < n; q++) m[i][q] -= f * m[r][q];
      }
      r++;
    }
    return r;
  }

  /** Gram-Schmidt on the rows of M, completed to R^4. */
  static double[][] rowBasis(double[][] M) {
    List<double[]> b = new ArrayList<>();
    List<double[]> cand = new ArrayList<>(Arrays.asList(M));
    for (int c = 0; c < 4; c++) { double[] e = new double[4]; e[c] = 1; cand.add(e); }
    for (double[] x : cand) {
      double[] y = x.clone();
      for (double[] q : b) { double d = 0; for (int c = 0; c < 4; c++) d += y[c] * q[c]; for (int c = 0; c < 4; c++) y[c] -= d * q[c]; }
      double nn = 0; for (double t : y) nn += t * t;
      if (nn > 1e-12) { nn = Math.sqrt(nn); for (int c = 0; c < 4; c++) y[c] /= nn; b.add(y); }
      if (b.size() == 4) break;
    }
    return b.toArray(new double[0][]);
  }
}
