import java.util.Random;

/**
 * W states, (|001> + |010> + |100>)/sqrt 3, in the rotor picture of Bell correlations
 * (CliffordMachine/docs/rotors-and-bell.md, "W states").
 *
 * A setting is a Bloch direction (w, z), held as a rotor so its phase survives at the poles. W's local symmetries are a
 * common rotation about the axis: the source draws one angle t, and every record is its setting seen through it,
 * phase t + phi, axis part z unchanged. The meeting reads the pairwise relations Re(w_j' conj(w_k')) = Re(w_j conj(w_k)),
 * the photon dropping out of each pair, and the axis parts.
 *
 * The meeting: one end k is read locally, x_k = +1 iff frac(phase/2pi) < (1 + z_k/3)/2, Malus's law at a third of the
 * strength, leaving a residual uniform in [0, 1). The other two are set together at the meeting, the residual choosing
 * their pair of results from the quantum conditional distribution given x_k, computed from the records.
 *
 * Run: java tools/WStateBench.java [samples per setting]
 */
public class WStateBench {

  static double frac(double v) { return v - Math.floor(v); }

  /** Quantum P(x1, x2, x3) on W from the eigen-spinors of n.sigma. th, ph: settings. */
  static double quantum(double[] th, double[] ph, int[] x) {
    double[] ar = new double[3], br = new double[3], bi = new double[3];
    for (int k = 0; k < 3; k++) {
      double c = Math.cos(th[k] / 2), s = Math.sin(th[k] / 2);
      ar[k] = x[k] > 0 ? c : s; // conj <0|psi>
      double m1 = x[k] > 0 ? s : -c; // <1|psi> = m1 e^{i ph}
      br[k] = m1 * Math.cos(ph[k]);
      bi[k] = -m1 * Math.sin(ph[k]); // conj
    }
    double re = 0, im = 0;
    for (int k = 0; k < 3; k++) {
      double pr = br[k], pi = bi[k];
      for (int j = 0; j < 3; j++) if (j != k) { pr *= ar[j]; pi *= ar[j]; }
      re += pr;
      im += pi;
    }
    return (re * re + im * im) / 3;
  }

  /** The closed form, from Bloch components: w_k = sin th e^{i ph}, z_k = cos th. */
  static double closed(double[] wr, double[] wi, double[] z, int[] x) {
    double s = 1;
    for (int k = 0; k < 3; k++) s += x[k] * z[k] / 3;
    int[][] pairs = {{0, 1}, {0, 2}, {1, 2}};
    for (int[] p : pairs) s += x[p[0]] * x[p[1]] * (2.0 / 3 * rel(wr, wi, p[0], p[1]) - z[p[0]] * z[p[1]] / 3);
    s += x[0] * x[1] * x[2] * (-z[0] * z[1] * z[2]
        + 2.0 / 3 * (z[0] * rel(wr, wi, 1, 2) + z[1] * rel(wr, wi, 0, 2) + z[2] * rel(wr, wi, 0, 1)));
    return s / 8;
  }

  /** Re(w_j conj(w_k)). */
  static double rel(double[] wr, double[] wi, int j, int k) { return wr[j] * wr[k] + wi[j] * wi[k]; }

  static int[] outcome(int i) { return new int[] {(i & 4) != 0 ? 1 : -1, (i & 2) != 0 ? 1 : -1, (i & 1) != 0 ? 1 : -1}; }
  static int index(int[] x) { return (x[0] > 0 ? 4 : 0) + (x[1] > 0 ? 2 : 0) + (x[2] > 0 ? 1 : 0); }

  /** Records: phase[k] = t + ph[k], z[k], sin th[k]. */
  static double[][] emit(double[] th, double[] ph, double t) {
    double[][] r = new double[3][3];
    for (int k = 0; k < 3; k++) { r[0][k] = t + ph[k]; r[1][k] = Math.cos(th[k]); r[2][k] = Math.sin(th[k]); }
    return r;
  }

  /** The joint read from records alone. */
  static double fromRecords(double[][] r, int[] x) {
    double[] wr = new double[3], wi = new double[3];
    for (int k = 0; k < 3; k++) { wr[k] = r[2][k] * Math.cos(r[0][k]); wi[k] = r[2][k] * Math.sin(r[0][k]); }
    return closed(wr, wi, r[1], x);
  }

  /** The meeting: end k local, the other two set together from the residual. */
  static int[] clicks(double[][] r, int k) {
    double v = frac(r[0][k] / (2 * Math.PI)), p = (1 + r[1][k] / 3) / 2;
    int xk;
    double res;
    if (v < p) { xk = 1; res = p > 0 ? v / p : 0; } else { xk = -1; res = p < 1 ? (v - p) / (1 - p) : 0; }
    int j = (k + 1) % 3, l = (k + 2) % 3;
    double pk = (1 + xk * r[1][k] / 3) / 2, acc = 0;
    int[] x = new int[3];
    x[k] = xk;
    int[][] opts = {{1, 1}, {1, -1}, {-1, 1}, {-1, -1}};
    for (int o = 0; o < 4; o++) {
      x[j] = opts[o][0];
      x[l] = opts[o][1];
      acc += Math.max(0, fromRecords(r, x)) / pk;
      if (res < acc || o == 3) break;
    }
    return x;
  }

  static double[] randomSettings(Random rng, double[] ph) {
    double[] th = new double[3];
    for (int k = 0; k < 3; k++) { th[k] = Math.acos(2 * rng.nextDouble() - 1); ph[k] = 7 * rng.nextDouble(); }
    return th;
  }

  public static void main(String[] args) {
    Random rng = new Random(20261221L);
    int count = args.length > 0 ? Integer.parseInt(args[0]) : 400_000;

    System.out.println("Part 0: the closed form, the symmetry and the records");
    double formErr = 0, sumErr = 0, recErr = 0, breakMax = 0;
    for (int trial = 0; trial < 20_000; trial++) {
      double[] ph = new double[3], th = randomSettings(rng, ph);
      double[] wr = new double[3], wi = new double[3], z = new double[3];
      for (int k = 0; k < 3; k++) { wr[k] = Math.sin(th[k]) * Math.cos(ph[k]); wi[k] = Math.sin(th[k]) * Math.sin(ph[k]); z[k] = Math.cos(th[k]); }
      double t = 7 * rng.nextDouble(), tot = 0;
      double[][] r = emit(th, ph, t);
      double[] ph2 = {ph[0] + t, ph[1] + 2 * t, ph[2] - 0.5 * t}; // unequal turns: not a symmetry
      for (int i = 0; i < 8; i++) {
        int[] x = outcome(i);
        double q = quantum(th, ph, x);
        tot += q;
        formErr = Math.max(formErr, Math.abs(q - closed(wr, wi, z, x)));
        recErr = Math.max(recErr, Math.abs(fromRecords(r, x) - q));
        breakMax = Math.max(breakMax, Math.abs(quantum(th, ph2, x) - q));
      }
      sumErr = Math.max(sumErr, Math.abs(tot - 1));
    }
    System.out.printf("  closed form against spinor amplitudes <= %.1e; probabilities sum to 1 within %.1e%n", formErr, sumErr);
    System.out.printf("  read from records after a common turn: <= %.1e; after unequal turns the distribution moves by up to %.3f%n%n",
        recErr, breakMax);

    System.out.println("Part 1: what the ends carry");
    {
      // CHSH of a pair: Horodecki's maximum from T = diag(2/3, 2/3, -1/3), and a search
      double horo = 2 * Math.sqrt(4.0 / 9 + 4.0 / 9), best = 0;
      for (int it = 0; it < 200_000; it++) {
        double[][] u = new double[4][];
        for (int k = 0; k < 4; k++) {
          double a = Math.acos(2 * rng.nextDouble() - 1), b = 7 * rng.nextDouble();
          u[k] = new double[] {Math.sin(a) * Math.cos(b), Math.sin(a) * Math.sin(b), Math.cos(a)};
        }
        double s = pairE(u[0], u[2]) + pairE(u[0], u[3]) + pairE(u[1], u[2]) - pairE(u[1], u[3]);
        best = Math.max(best, Math.abs(s));
      }
      System.out.printf("  each end alone: <x> = z/3; a pair in the plane: <x_j x_k> = (2/3) cos(phi_j - phi_k)%n");
      System.out.printf("  a pair's CHSH: Horodecki's maximum %.4f, random search %.4f, local bound 2%n", horo, best);
      double[] m = merminMax(rng);
      System.out.printf("  the three together, Mermin's E(ABB') + E(A'BB) + ... - E(AAA): maximum found %.4f, local bound 2%n%n", m[0]);
    }

    System.out.println("Part 2: two ends on the axis (both at +z), the frame phases arbitrary");
    System.out.println("  quantum: P(-,-) = 0 and P(-) = 1/3 at each end, whatever the phases");
    {
      // two clicks read locally from their own records, Malus at a third of the strength, the common photon t
      double minPP = 1, maxPP = 0;
      for (int trial = 0; trial < 50; trial++) {
        double p1 = 7 * rng.nextDouble(), p2 = 7 * rng.nextDouble();
        int both = 0, n = 200_000;
        for (int m = 0; m < n; m++) {
          double t = 2 * Math.PI * rng.nextDouble();
          boolean a = frac((t + p1) / (2 * Math.PI)) >= 2.0 / 3, b = frac((t + p2) / (2 * Math.PI)) >= 2.0 / 3;
          if (a && b) both++;
        }
        minPP = Math.min(minPP, both / (double) n);
        maxPP = Math.max(maxPP, both / (double) n);
      }
      System.out.printf("  two local clicks on the common photon: P(-,-) from %.4f to %.4f over 50 pairs of phases, where it must be 0 for all;%n", minPP, maxPP);
      System.out.println("  averaged over the phases it is (1/3)(1/3) = 0.1111 for any such clicks (proved: w_two_local_impossible)");
    }
    System.out.println();

    System.out.printf("Part 3: the meeting, one end local and two set, %d samples per setting%n", count);
    System.out.printf("  (one standard error is at most %.4f per cell)%n", Math.sqrt(0.25 / count));
    for (int k = 0; k < 3; k++) {
      double dev = 0;
      for (int trial = 0; trial < 8; trial++) {
        double[] ph = new double[3], th = trial == 0 ? new double[] {0, 0, 0} : trial == 1
            ? new double[] {Math.PI / 2, Math.PI / 2, Math.PI / 2} : randomSettings(rng, ph);
        if (trial < 2) for (int i = 0; i < 3; i++) ph[i] = 7 * rng.nextDouble();
        double[] p = new double[8];
        for (int m = 0; m < count; m++) p[index(clicks(emit(th, ph, 2 * Math.PI * rng.nextDouble()), k))] += 1.0 / count;
        for (int i = 0; i < 8; i++) dev = Math.max(dev, Math.abs(p[i] - quantum(th, ph, outcome(i))));
      }
      System.out.printf("  end %d local: max |P - P_quantum| = %.4f over 8 settings (all on the axis, all in the plane, 6 random)%n",
          k + 1, dev);
    }
    {
      double[] m = merminMax(rng);
      double[] a = {m[1], m[2]}, b = {m[3], m[4]}; // th, ph of A and A' (same for every end)
      double[][] sets = {{b[0], a[0], a[0]}, {a[0], b[0], a[0]}, {a[0], a[0], b[0]}, {b[0], b[0], b[0]}};
      double[][] phs = {{b[1], a[1], a[1]}, {a[1], b[1], a[1]}, {a[1], a[1], b[1]}, {b[1], b[1], b[1]}};
      double sum = 0;
      for (int s = 0; s < 4; s++) {
        double e = 0;
        for (int mm = 0; mm < count; mm++) {
          int[] x = clicks(emit(sets[s], phs[s], 2 * Math.PI * rng.nextDouble()), 0);
          e += x[0] * x[1] * x[2] / (double) count;
        }
        sum += s < 3 ? e : -e;
      }
      System.out.printf("  Mermin's sum in the meeting at the best settings found: %.4f (quantum %.4f)%n", sum, m[0]);
    }
    System.out.println();
    System.out.println("Part 4: a pair of ends with any hidden variables: is there a Bell inequality it breaks? (LP)");
    pairLp(rng);
  }

  /** E(x_j x_k) of a pair, Bloch vectors u, v: u.T.v with T = diag(2/3, 2/3, -1/3). */
  static double pairE(double[] u, double[] v) { return 2.0 / 3 * (u[0] * v[0] + u[1] * v[1]) - u[2] * v[2] / 3; }

  /** The triple correlator from the closed form. */
  static double tripleE(double[] th, double[] ph) {
    double e = 0;
    for (int i = 0; i < 8; i++) {
      int[] x = outcome(i);
      e += x[0] * x[1] * x[2] * quantum(th, ph, x);
    }
    return e;
  }

  /** Max over A, A' (the same pair at every end) of E(A'AA) + E(AA'A) + E(AAA') - E(A'A'A'). Returns {value, thA, phA, thA', phA'}. */
  static double[] merminMax(Random rng) {
    double best = -9;
    double[] arg = null;
    for (int restart = 0; restart < 30; restart++) {
      double[] g = {Math.PI * rng.nextDouble(), 7 * rng.nextDouble(), Math.PI * rng.nextDouble(), 7 * rng.nextDouble()};
      double cur = mermin(g), step = 0.4;
      for (int it = 0; it < 3000; it++) {
        double[] h = g.clone();
        for (int k = 0; k < 4; k++) h[k] += step * rng.nextGaussian();
        double v = mermin(h);
        if (v > cur) { cur = v; g = h; } else step *= 0.999;
      }
      if (cur > best) { best = cur; arg = g; }
    }
    return new double[] {best, arg[0], arg[1], arg[2], arg[3]};
  }

  static double mermin(double[] g) {
    double ta = g[0], pa = g[1], tb = g[2], pb = g[3];
    return tripleE(new double[] {tb, ta, ta}, new double[] {pb, pa, pa}) + tripleE(new double[] {ta, tb, ta}, new double[] {pa, pb, pa})
        + tripleE(new double[] {ta, ta, tb}, new double[] {pa, pa, pb}) - tripleE(new double[] {tb, tb, tb}, new double[] {pb, pb, pb});
  }
  static double vstar(double[][] a, double[][] b, double[] ra, double[] rb, double[][] T) {
    int N = a.length, M = b.length, sa = 1 << N, sb = 1 << M, nq = sa * sb, nv = nq + 1;
    int m = N * M + N + M + 1;
    double[][] A = new double[m][nv];
    double[] rhs = new double[m];
    for (int la = 0; la < sa; la++)
      for (int lb = 0; lb < sb; lb++) {
        int col = la * sb + lb;
        for (int i = 0; i < N; i++) {
          int ai = ((la >> i) & 1) != 0 ? 1 : -1;
          for (int j = 0; j < M; j++) {
            int bj = ((lb >> j) & 1) != 0 ? 1 : -1;
            A[i * M + j][col] = ai * bj;
          }
          A[N * M + i][col] = ai;
        }
        for (int j = 0; j < M; j++) A[N * M + N + j][col] = ((lb >> j) & 1) != 0 ? 1 : -1;
        A[m - 1][col] = 1;
      }
    for (int i = 0; i < N; i++) {
      for (int j = 0; j < M; j++) {
        double e = 0;
        for (int p = 0; p < 3; p++) for (int q = 0; q < 3; q++) e += a[i][p] * T[p][q] * b[j][q];
        A[i * M + j][nq] = -e;
      }
      A[N * M + i][nq] = -(a[i][0] * ra[0] + a[i][1] * ra[1] + a[i][2] * ra[2]);
    }
    for (int j = 0; j < M; j++) A[N * M + N + j][nq] = -(b[j][0] * rb[0] + b[j][1] * rb[1] + b[j][2] * rb[2]);
    rhs[m - 1] = 1;
    double[] c = new double[nv];
    c[nq] = 1;
    return simplexMax(A, rhs, c);
  }

  /** max c.x, A x = b, x >= 0; two-phase, Bland's rule. Returns +inf if unbounded, NaN if infeasible. */
  static double simplexMax(double[][] A, double[] b, double[] c) {
    int m = A.length, n = A[0].length, W = n + m + 1;
    double[][] t = new double[m][W];
    int[] basis = new int[m];
    for (int i = 0; i < m; i++) {
      double s = b[i] < 0 ? -1 : 1;
      for (int j = 0; j < n; j++) t[i][j] = s * A[i][j];
      t[i][n + i] = 1;
      t[i][W - 1] = s * b[i];
      basis[i] = n + i;
    }
    double[] obj1 = new double[n + m];
    for (int i = 0; i < m; i++) obj1[n + i] = -1;
    run(t, basis, obj1, n + m);
    double inf = 0;
    for (int i = 0; i < m; i++) if (basis[i] >= n) inf += t[i][W - 1];
    if (inf > 1e-7) return Double.NaN;
    for (int i = 0; i < m; i++) {
      if (basis[i] < n) continue;
      for (int j = 0; j < n; j++) if (Math.abs(t[i][j]) > 1e-9) { pivot(t, basis, i, j); break; }
    }
    double[] obj2 = new double[n + m];
    System.arraycopy(c, 0, obj2, 0, n);
    if (!run(t, basis, obj2, n)) return Double.POSITIVE_INFINITY;
    double v = 0;
    for (int i = 0; i < m; i++) if (basis[i] < n) v += c[basis[i]] * t[i][W - 1];
    return v;
  }

  /** Maximize obj over columns < allowed. False if unbounded. */
  static boolean run(double[][] t, int[] basis, double[] obj, int allowed) {
    int m = t.length, W = t[0].length;
    for (int it = 0; it < 200000; it++) {
      int enter = -1;
      for (int j = 0; j < allowed; j++) {
        double rc = obj[j];
        for (int i = 0; i < m; i++) rc -= obj[basis[i]] * t[i][j];
        if (rc > EPS) { enter = j; break; }
      }
      if (enter < 0) return true;
      int leave = -1;
      double best = Double.POSITIVE_INFINITY;
      for (int i = 0; i < m; i++) {
        if (t[i][enter] > EPS) {
          double r = t[i][W - 1] / t[i][enter];
          if (r < best - 1e-12 || (Math.abs(r - best) <= 1e-12 && basis[i] < basis[leave])) { best = r; leave = i; }
        }
      }
      if (leave < 0) return false;
      pivot(t, basis, leave, enter);
    }
    throw new IllegalStateException("simplex did not finish");
  }

  static void pivot(double[][] t, int[] basis, int r, int c) {
    int m = t.length, W = t[0].length;
    double p = t[r][c];
    for (int j = 0; j < W; j++) t[r][j] /= p;
    for (int i = 0; i < m; i++) {
      if (i == r) continue;
      double f = t[i][c];
      if (f == 0) continue;
      for (int j = 0; j < W; j++) t[i][j] -= f * t[r][j];
    }
    basis[r] = c;
  }

  static final double EPS = 1e-9;

  static double[] unit(double th, double ph) { return new double[] {Math.sin(th) * Math.cos(ph), Math.sin(th) * Math.sin(ph), Math.cos(th)}; }

  /** Part 4: search for settings at which a pair's distribution has no local model (critical visibility below 1). */
  static void pairLp(Random rng) {
    double[][] T = {{2.0 / 3, 0, 0}, {0, 2.0 / 3, 0}, {0, 0, -1.0 / 3}};
    double[] r = {0, 0, 1.0 / 3};
    double[][] Ts = {{-1, 0, 0}, {0, -1, 0}, {0, 0, -1}};
    double[] z0 = {0, 0, 0};
    double[][] a2 = {unit(Math.PI / 2, 0), unit(Math.PI / 2, Math.PI / 2)};
    double[][] b2 = {unit(Math.PI / 2, Math.PI / 4), unit(Math.PI / 2, -Math.PI / 4)};
    System.out.printf("  check on the singlet at CHSH's settings: v* = %.5f (want 1/sqrt 2 = 0.70711)%n", vstar(a2, b2, z0, z0, Ts));
    for (int N = 2; N <= 3; N++) {
      double best = Double.POSITIVE_INFINITY;
      for (int restart = 0; restart < 40; restart++) {
        double[][] ang = new double[2 * N][2];
        for (double[] g : ang) { g[0] = Math.acos(2 * rng.nextDouble() - 1); g[1] = 2 * Math.PI * rng.nextDouble(); }
        double cur = evalLp(ang, N, r, T), step = 0.5;
        for (int it = 0; it < 400; it++) {
          double[][] nb = new double[2 * N][2];
          for (int k = 0; k < 2 * N; k++) { nb[k][0] = ang[k][0] + step * rng.nextGaussian(); nb[k][1] = ang[k][1] + step * rng.nextGaussian(); }
          double v = evalLp(nb, N, r, T);
          if (v < cur) { cur = v; ang = nb; } else step *= 0.995;
        }
        best = Math.min(best, cur);
      }
      System.out.printf("  %d settings per end: smallest critical visibility found %.5f (below 1 would mean no local model)%n", N, best);
    }
  }

  static double evalLp(double[][] ang, int N, double[] r, double[][] T) {
    double[][] a = new double[N][], b = new double[N][];
    for (int k = 0; k < N; k++) { a[k] = unit(ang[k][0], ang[k][1]); b[k] = unit(ang[N + k][0], ang[N + k][1]); }
    return vstar(a, b, r, r, T);
  }
}
