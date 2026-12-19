import java.util.*;

/**
 * Rung 1 of the baseline (AlgebraicPhysics/docs/baseline.md): the filled sea of the Thirring walk by Bethe ansatz.
 * Not part of any library. Needs FilledSeaBench for the exact spectra it checks against:
 *
 *   javac -d out tools/FilledSeaBench.java tools/BetheBench.java && java -cp out BetheBench
 *
 * One sublattice of the walk, with the meeting on the coin's pair, is a ring of N = 2L qubits under the brickwork of
 * g = fSWAP·fock(C)·thirring(z) (FilledSeaBench). Up to a phase e^{iπ/2} per particle per layer, g is the gate of
 * Aleiner (arXiv:2107.05715, eq. 21) with α = μ − π/2 and 2ϕ = χ, so U_ours = (−1)^n U_A, and with U_ours = e^{−iE}
 * and U_A = e^{iE_A}, E = −E_A − nπ. His Bethe equations (eqs. 61, 62a–c), for a ring of spins, with the fermion
 * ring's twist (−1)^{n−1} added:
 *   e^{iq(v_j)L} = (−1)^{n−1} Π_{k≠j} S(v_j − v_k),   S(x) = sinh(x + iη)/sinh(x − iη),
 *   e^{iq(v)} = Π_± sinh(v ± θ/2 + iη/2)/sinh(v ± θ/2 − iη/2),
 *   e^{iE_A} = e^{2inϕ} Π_j sinh(v_j − θ/2 − iη/2) sinh(v_j + θ/2 + iη/2)/[sinh(v_j − θ/2 + iη/2) sinh(v_j + θ/2 − iη/2)],
 *   tan ϕ = sin α cos η/√(cos²α + sin²α sin²η),  tan α = sinh θ/sin η,
 * with each root on Im v = 0 or Im v = π/2.
 */
public class BetheBench {

  static double mu, chi, alpha, phi, eta, theta;
  static int L;

  /** η and θ from (α, ϕ), eq. 62c; η by bisection on (0, π). */
  static void params() {
    alpha = mu - Math.PI / 2;
    phi = chi / 2;
    double sa = Math.sin(alpha), ca = Math.cos(alpha), tp = Math.tan(phi);
    double lo = 1e-12, hi = Math.PI - 1e-12;
    // f(η) = sin α cos η − tan ϕ √(cos²α + sin²α sin²η), monotone in η for the signs used here
    for (int it = 0; it < 200; it++) {
      double m = (lo + hi) / 2;
      double f = sa * Math.cos(m) - tp * Math.sqrt(ca * ca + sa * sa * Math.sin(m) * Math.sin(m));
      double flo = sa * Math.cos(lo) - tp * Math.sqrt(ca * ca + sa * sa * Math.sin(lo) * Math.sin(lo));
      if (Math.signum(f) == Math.signum(flo)) lo = m; else hi = m;
    }
    eta = (lo + hi) / 2;
    double s = Math.tan(alpha) * Math.sin(eta);
    theta = Math.log(s + Math.sqrt(s * s + 1));
  }

  // ---- continuous phases on the two lines: x real, par 0 for Im v = 0, 1 for Im v = π/2

  /** arg of sinh(x + ia)/sinh(x − ia) (par 0) or of cosh(x + ia)/cosh(x − ia) (par 1), continuous in x. */
  static double ph(double x, double a, int par) {
    return par == 0 ? 2 * Math.atan2(Math.cosh(x) * Math.sin(a), Math.sinh(x) * Math.cos(a))
        : 2 * Math.atan2(Math.sinh(x) * Math.sin(a), Math.cosh(x) * Math.cos(a));
  }

  static double q(double x, int par) { return ph(x + theta / 2, eta / 2, par) + ph(x - theta / 2, eta / 2, par); }

  /** E_A of one root, less 2ϕ: arg of sinh(v − θ/2 − iη/2) sinh(v + θ/2 + iη/2)/[…]. */
  static double eA(double x, int par) { return -ph(x - theta / 2, eta / 2, par) + ph(x + theta / 2, eta / 2, par); }

  /** Θ(v_j − v_k) = arg S, for roots on lines par_j, par_k. */
  static double Th(double x, int pj, int pk) { return ph(x, eta, pj ^ pk); }

  /** E of the walk (two ticks) for a set of roots, wrapped. */
  static double energy(double[] x, int[] par) {
    int n = x.length;
    double e = 2 * n * phi;
    for (int j = 0; j < n; j++) e += eA(x[j], par[j]);
    return FilledSeaBench.wrapPi(-e - n * Math.PI);
  }

  static double momentum(double[] x, int[] par) {
    double Q = 0;
    for (int j = 0; j < x.length; j++) Q += q(x[j], par[j]);
    return FilledSeaBench.wrapPi(Q);
  }

  /** Residuals of the Bethe equations, mod 2π, in log form. */
  static double[] residual(double[] x, int[] par) {
    int n = x.length;
    double[] r = new double[n];
    for (int j = 0; j < n; j++) {
      double s = L * q(x[j], par[j]) - Math.PI * (n - 1);
      for (int k = 0; k < n; k++) if (k != j) s -= Th(x[j] - x[k], par[j], par[k]);
      r[j] = FilledSeaBench.wrapPi(s);
    }
    return r;
  }

  /** Newton on the wrapped residuals, numeric Jacobian. Returns null if it fails. */
  static double[] solve(double[] x0, int[] par) {
    int n = x0.length;
    double[] x = x0.clone();
    for (int it = 0; it < 100; it++) {
      double[] r = residual(x, par);
      double nr = 0;
      for (double v : r) nr = Math.max(nr, Math.abs(v));
      if (nr < 1e-12) return x;
      double[][] J = new double[n][n];
      for (int c = 0; c < n; c++) {
        double h = 1e-7;
        double[] xp = x.clone();
        xp[c] += h;
        double[] rp = residual(xp, par);
        for (int i = 0; i < n; i++) J[i][c] = FilledSeaBench.wrapPi(rp[i] - r[i]) / h;
      }
      double[] dx = gauss(J, r);
      if (dx == null) return null;
      double step = 1;
      for (double d : dx) step = Math.min(step, 1 / Math.max(1e-300, Math.abs(d)));
      for (int i = 0; i < n; i++) x[i] -= dx[i] * Math.min(1, step * 1.0);
      for (double v : x) if (Math.abs(v) > 40 || Double.isNaN(v)) return null;
    }
    return null;
  }

  static double[] gauss(double[][] A0, double[] b0) {
    int n = b0.length;
    double[][] A = new double[n][];
    for (int i = 0; i < n; i++) A[i] = A0[i].clone();
    double[] b = b0.clone();
    for (int c = 0; c < n; c++) {
      int p = c;
      for (int i = c + 1; i < n; i++) if (Math.abs(A[i][c]) > Math.abs(A[p][c])) p = i;
      if (Math.abs(A[p][c]) < 1e-300) return null;
      double[] t = A[p]; A[p] = A[c]; A[c] = t;
      double tb = b[p]; b[p] = b[c]; b[c] = tb;
      for (int i = c + 1; i < n; i++) {
        double f = A[i][c] / A[c][c];
        for (int j = c; j < n; j++) A[i][j] -= f * A[c][j];
        b[i] -= f * b[c];
      }
    }
    double[] x = new double[n];
    for (int i = n - 1; i >= 0; i--) {
      double s = b[i];
      for (int j = i + 1; j < n; j++) s -= A[i][j] * x[j];
      x[i] = s / A[i][i];
    }
    return x;
  }

  /** Every ED level at T₂-momentum k for n particles, from FilledSeaBench. */
  static double[] ed(int n, double k) {
    FilledSeaBench.N = 2 * L; FilledSeaBench.mu = mu; FilledSeaBench.chi = chi;
    return FilledSeaBench.quasi(n, k);
  }

  /** Distance from E to the nearest ED level at momentum Q (either sign of Q, since the conventions may differ). */
  static double edDist(int n, double E, double Q, Map<String, double[]> cache) {
    double best = 1e9;
    for (double sg : new double[]{1, -1}) {
      int j = (int) Math.round(Math.floorMod(Math.round(sg * Q * L / (2 * Math.PI)), L));
      double[] lv = cache.computeIfAbsent(n + ":" + j, s -> ed(n, 2 * Math.PI * Integer.parseInt(s.split(":")[1]) / L));
      for (double e : lv) best = Math.min(best, Math.abs(FilledSeaBench.wrapPi(e - E)));
    }
    return best;
  }

  static void fewBody(int n) {
    Map<String, double[]> cache = new HashMap<>();
    // all roots on either line; starts on a grid
    List<double[]> sols = new ArrayList<>();
    List<int[]> pars = new ArrayList<>();
    Random rnd = new Random(3);
    int[][] parSets = n == 1 ? new int[][]{{0}, {1}} : new int[][]{{0, 0}, {0, 1}, {1, 1}};
    for (int[] par : parSets) for (int t = 0; t < (n == 1 ? 400 : 4000); t++) {
      double[] x0 = new double[n];
      for (int i = 0; i < n; i++) x0[i] = rnd.nextGaussian() * 2.5;
      double[] x = solve(x0, par);
      if (x == null) continue;
      boolean dup = false;
      for (int i = 0; i < x.length; i++) for (int j = i + 1; j < x.length; j++) if (par[i] == par[j] && Math.abs(x[i] - x[j]) < 1e-6) dup = true;
      if (dup) continue;
      double[] key = x.clone();
      // order-independent dedupe
      for (int s = 0; s < sols.size(); s++) {
        double[] y = sols.get(s);
        int[] py = pars.get(s);
        if (Arrays.equals(py, par)) {
          boolean same = true, swapped = n == 2 && par[0] == par[1];
          for (int i = 0; i < n; i++) if (Math.abs(y[i] - x[i]) > 1e-6) same = false;
          if (swapped && Math.abs(y[0] - x[1]) < 1e-6 && Math.abs(y[1] - x[0]) < 1e-6) same = true;
          if (same) { dup = true; break; }
        }
      }
      if (!dup) { sols.add(key); pars.add(par); }
    }
    double worst = 0;
    for (int s = 0; s < sols.size(); s++) {
      double E = energy(sols.get(s), pars.get(s)), Q = momentum(sols.get(s), pars.get(s));
      worst = Math.max(worst, edDist(n, E, Q, cache));
    }
    long total = 1;
    for (int i = 0; i < n; i++) total = total * (2 * L - i) / (i + 1);
    System.out.printf("    %d particle(s), N = %d: %d Bethe solutions with real parts on the two lines (of %d states); "
        + "largest distance to an exact level %.1e%n", n, 2 * L, sols.size(), total, worst);
  }

  // ============================================================ free roots

  /** Free roots: momenta q on line 1 (|q| < 2η) or line 0, inverted by bisection. */
  static double[] rootFor(double qq, int line) {
    // on line 1, q increases from −2η to 2η; on line 0, q decreases from 4π − 2η to 2η (mod 2π)
    double lo = -40, hi = 40;
    for (int it = 0; it < 200; it++) {
      double m = (lo + hi) / 2;
      // unwrapped: line 1 takes q in (−2η, 2η), line 0 in (2η, 4π − 2η)
      double tq = line == 1 ? FilledSeaBench.wrapPi(qq) : 2 * Math.PI + FilledSeaBench.wrapPi(qq - 2 * Math.PI);
      double d = q(m, line) - tq;
      if ((line == 1) == (d < 0)) lo = m; else hi = m;
    }
    return new double[]{(lo + hi) / 2, line == 1 ? Math.PI / 2 : 0};
  }


  // ============================================================ roots kept on their lines, analytic Jacobian

  static double dph(double x, double a, int par) {
    double sh = Math.sinh(x);
    return par == 0 ? -Math.sin(2 * a) / (sh * sh + Math.sin(a) * Math.sin(a)) : Math.sin(2 * a) / (sh * sh + Math.cos(a) * Math.cos(a));
  }
  static double dq(double x, int par) { return dph(x + theta / 2, eta / 2, par) + dph(x - theta / 2, eta / 2, par); }

  /** G_j = L q(x_j) − π(n − 1) − Σ_k Θ(x_j − x_k) − 2π I_j, all on continuous branches. */
  static double[] G(double[] x, int[] par, int[] I) {
    int n = x.length;
    double[] g = new double[n];
    for (int j = 0; j < n; j++) {
      double s = L * q(x[j], par[j]) - Math.PI * (n - 1) - 2 * Math.PI * I[j];
      for (int k = 0; k < n; k++) if (k != j) s -= Th(x[j] - x[k], par[j], par[k]);
      g[j] = s;
    }
    return g;
  }

  /** The quantum numbers of roots x: I_j = round((G_j without I)/2π). */
  static int[] quantum(double[] x, int[] par) {
    int[] I = new int[x.length];
    double[] g = G(x, par, I);
    for (int j = 0; j < x.length; j++) I[j] = (int) Math.round(g[j] / (2 * Math.PI));
    return I;
  }

  /** The roots that ran off toward infinity in the last failed lineSolve. */
  static boolean[] escaped = new boolean[0];

  static double[] lineSolve(double[] x0, int[] par, int[] I) {
    int n = x0.length;
    double[] x = x0.clone();
    escaped = new boolean[n];
    for (int it = 0; it < 200; it++) {
      double[] g = G(x, par, I);
      double nr = 0;
      for (double v : g) nr = Math.max(nr, Math.abs(v));
      if (nr < 1e-10) return x;
      double[][] J = new double[n][n];
      for (int j = 0; j < n; j++) {
        J[j][j] = L * dq(x[j], par[j]);
        for (int k = 0; k < n; k++) if (k != j) {
          double d = dph(x[j] - x[k], eta, par[j] ^ par[k]);
          J[j][j] -= d; J[j][k] += d;
        }
      }
      double[] dx = gauss(J, g);
      if (dx == null) return null;
      double big = 0;
      for (double d : dx) big = Math.max(big, Math.abs(d));
      double damp = big > 1 ? 1 / big : 1;
      for (int i = 0; i < n; i++) x[i] -= dx[i] * damp;
      for (double v : x) if (Double.isNaN(v)) { escaped = new boolean[n]; return null; }
      boolean[] esc = new boolean[n];
      boolean any = false;
      for (int i = 0; i < n; i++) if (Math.abs(x[i]) > 30) { esc[i] = true; any = true; }
      if (any) { escaped = esc; return null; }
    }
    return null;
  }

  static double lineEnergy(double[] x, int[] par) {
    int n = x.length;
    double e = 2 * n * phi;
    for (int j = 0; j < n; j++) e += eA(x[j], par[j]);
    return -e - n * Math.PI;   // unwrapped
  }

  /** Vacuum, hole and particle–hole at rest, on a ring of L cells (L odd), followed from χ = 0 to target. Returns
   *  {M, M₁} per two ticks, M from the hole, M = (E_hole − E_vac) − χ, M₁ = E_ph − E_vac; NaN where a state is lost. */
  static double[] seaStates(double target, int steps) {
    chi = 0; params();
    int H = (L - 1) / 2;
    double[] xv = new double[L], xh = new double[L - 1], xp = new double[L];
    int[] pv = new int[L], ph_ = new int[L - 1], pp = new int[L];
    for (int I = -H, a = 0, b = 0; I <= H; I++, a++) {
      double x = rootFor(2 * Math.PI * I / L, 1)[0];
      xv[a] = x; pv[a] = 1;
      if (I != 0) { xh[b] = x; ph_[b] = 1; xp[b] = x; pp[b] = 1; b++; }
    }
    xp[L - 1] = rootFor(0, 0)[0]; pp[L - 1] = 0;
    double[] Ev = trace(xv, pv, target, steps), Eh = trace(xh, ph_, target, steps), Ep = trace(xp, pp, target, steps);
    chi = target; params();
    double M = FilledSeaBench.wrapPi(Eh[0] - Ev[0] - chi);
    double M1 = FilledSeaBench.wrapPi(Ep[0] - Ev[0]);
    return new double[]{M, M1, Ev[1] + Eh[1] + Ep[1]};
  }

  // ---- a root as one coordinate u on a circle of length 4π: line 1 for u ∈ (−2η, 2η), line 0 for u ∈ (2η, 4π − 2η);
  //      the lines meet at x = ±∞, so a root crosses from one to the other through u = ±2η with nothing special

  static double wrapU(double u) {
    double lo = -2 * eta, w = (u - lo) % (4 * Math.PI);
    if (w < 0) w += 4 * Math.PI;
    return lo + w;
  }
  /** a difference on the 4π circle, in (−2π, 2π] */
  static double circ(double d) { d %= 4 * Math.PI; if (d > 2 * Math.PI) d -= 4 * Math.PI; if (d <= -2 * Math.PI) d += 4 * Math.PI; return d; }
  static int lineOf(double u) { return wrapU(u) < 2 * eta ? 1 : 0; }

  /** x with q(x, line) = u, by bisection (q rises on line 1 and falls on line 0). */
  static double xOf(double u) {
    u = wrapU(u);
    int line = lineOf(u);
    double lo = -60, hi = 60;
    for (int it = 0; it < 120; it++) {
      double m = (lo + hi) / 2, d = q(m, line) - u;
      if ((line == 1) == (d < 0)) lo = m; else hi = m;
    }
    return (lo + hi) / 2;
  }

  /** G_j = L u_j − π(n − 1) − Σ_k Θ(x_j − x_k), mod 2π (the quantum numbers are kept by the continuation, not here). */
  static double[] Gu(double[] u, double[] x, int[] ln, int[] I) {
    int n = u.length;
    double[] g = new double[n];
    for (int j = 0; j < n; j++) {
      double s = L * u[j] - Math.PI * (n - 1) - 2 * Math.PI * I[j];
      for (int k = 0; k < n; k++) if (k != j) s -= Th(x[j] - x[k], ln[j], ln[k]);
      g[j] = FilledSeaBench.wrapPi(s);
    }
    return g;
  }

  static double[] uSolve(double[] u0, int[] I) {
    int n = u0.length;
    double[] u = u0.clone();
    for (int it = 0; it < 100; it++) {
      double[] x = new double[n];
      int[] ln = new int[n];
      for (int j = 0; j < n; j++) { x[j] = xOf(u[j]); ln[j] = lineOf(u[j]); }
      double[] g = Gu(u, x, ln, I);
      double nr = 0;
      for (double v : g) nr = Math.max(nr, Math.abs(v));
      if (nr < 1e-10) return u;
      double[] xp = new double[n];
      for (int j = 0; j < n; j++) { double d = dq(x[j], ln[j]); xp[j] = Math.abs(d) < 1e-300 ? 0 : 1 / d; }
      double[][] J = new double[n][n];
      for (int j = 0; j < n; j++) {
        J[j][j] = L;
        for (int k = 0; k < n; k++) if (k != j) {
          double d = dph(x[j] - x[k], eta, ln[j] ^ ln[k]);
          J[j][j] -= d * xp[j]; J[j][k] += d * xp[k];
        }
      }
      double[] du = gauss(J, g);
      if (du == null) return null;
      double big = 0;
      for (double d : du) big = Math.max(big, Math.abs(d));
      double damp = big > 0.3 ? 0.3 / big : 1;
      for (int i = 0; i < n; i++) u[i] -= du[i] * damp;
    }
    return null;
  }

  static double uEnergy(double[] u) {
    int n = u.length;
    double e = 2 * n * phi;
    for (int j = 0; j < n; j++) e += eA(xOf(u[j]), lineOf(u[j]));
    return -e - n * Math.PI;
  }

  /** Follows a state from χ = 0 to target on fixed lines, in x, halving the step where Newton fails; this keeps every
   *  root on its line, which is right for the sea at weak and moderate coupling on any ring. When roots run off to
   *  x = ±∞, they have reached the end of their line, where the two lines meet (q = ±2η): the state is then carried a
   *  short way in u, through which a root passes from one line to the other, until those roots are back at finite x on
   *  the other line, and the fixed-line continuation resumes. Returns {E at target, roots that changed line}; E is NaN
   *  if the state is lost. */
  static double[] trace(double[] x, int[] par, double target, int steps) {
    x = x.clone(); par = par.clone();
    int n = x.length;
    chi = 0; params();
    int[] I = quantum(x, par);
    double c = 0, h0 = target / steps, h = h0;
    int moved = 0;
    while (Math.abs(c - target) > 1e-15) {
      double next = Math.abs(target - c) < Math.abs(h) ? target : c + h;
      chi = next; params();
      double[] y = lineSolve(x, par, I);
      if (y != null) { x = y; c = next; if (Math.abs(h) < Math.abs(h0)) h *= 2; continue; }
      boolean any = false;
      for (boolean b : escaped) any |= b;
      if (!any || Math.abs(h) > Math.abs(h0) / 100) {
        h /= 2;
        if (Math.abs(h) < Math.abs(h0) * 1e-6) { chi = target; params(); return new double[]{Double.NaN, moved}; }
        continue;
      }
      // the passage in u, in small steps, until every root that ran off is back below |x| = 8 on the other line
      // the roots that ran off, and any as far out (the mirror of a pair at ±x crosses with it)
      boolean[] run = escaped.clone();
      double far = 0;
      for (int j = 0; j < n; j++) if (run[j]) far = Math.max(far, Math.abs(x[j]));
      for (int j = 0; j < n; j++) if (Math.abs(x[j]) > far - 1) run[j] = true;
      chi = c; params();
      double[] u = new double[n];
      for (int j = 0; j < n; j++) u[j] = q(x[j], par[j]);
      double hu = h0 / 20;
      boolean through = false;
      for (int k = 0; k < 4000 && Math.abs(c - target) > 1e-15; k++) {
        double nu = Math.abs(target - c) < Math.abs(hu) ? target : c + hu;
        chi = nu; params();
        double[] v = uSolve(u, new int[n]);
        // only the roots that ran off may change line
        for (int j = 0; v != null && j < n; j++) if (!run[j] && lineOf(v[j]) != par[j]) v = null;
        if (v == null) { hu /= 2; if (Math.abs(hu) < Math.abs(h0) * 1e-7) break; continue; }
        u = v; c = nu;
        if (Math.abs(hu) < Math.abs(h0) / 20) hu *= 2;
        through = true;
        for (int j = 0; j < n; j++) if (run[j] && (lineOf(u[j]) == par[j] || Math.abs(xOf(u[j])) > 8)) through = false;
        if (through) break;
      }
      if (!through && Math.abs(c - target) > 1e-15) { chi = target; params(); return new double[]{Double.NaN, moved}; }
      for (int j = 0; j < n; j++) { if (lineOf(u[j]) != par[j]) moved++; x[j] = xOf(u[j]); par[j] = lineOf(u[j]); }
      chi = c; params();
      I = quantum(x, par);
      h = h0;
    }
    return new double[]{lineEnergy(x, par), moved};
  }

  static double pFromChi(double c) { return (Math.PI - Math.abs(c)) / (Math.PI + Math.abs(c)); }

  public static void main(String[] args) {
    System.out.println("Part 1. The Bethe equations against the exact spectra, one and two particles");
    for (double[] p : new double[][]{{0.5, -0.5}, {0.5, -1.5707963}, {0.3, -2.0}, {0.5, 0.5}}) {
      mu = p[0]; chi = p[1];
      params();
      System.out.printf("  mu = %.2f, chi = %+.4f: alpha = %.4f, phi = %.4f, eta = %.6f, theta = %.6f%n", mu, chi, alpha, phi, eta, theta);
      L = 5;
      fewBody(1);
      fewBody(2);
    }
    System.out.println();
    System.out.println("Part 2. Vacuum, hole and particle-hole at rest as roots on the two lines, against the exact runs (FilledSeaBench)");
    for (double[] p : new double[][]{{0.5, -0.5}, {0.5, -1.0}, {0.5, -1.5707963}, {0.5, -2.0}, {0.2, -1.5707963}, {0.2, -2.0}}) {
      mu = p[0];
      StringBuilder sb = new StringBuilder();
      for (int LL : new int[]{5, 7}) {
        L = LL;
        double[] r = seaStates(p[1], 40);
        sb.append(String.format("  N = %d: M = %.5f, M1/M = %.4f (%d line crossings);", 2 * L, r[0], r[1] / r[0], (int) r[2]));
      }
      System.out.printf("  mu = %.2f, chi = %+.4f:%s%n", mu, p[1], sb);
    }
    if (args.length > 0 && args[0].equals("small")) return;
    System.out.println();
    System.out.println("Part 3. Large rings: M1/M toward the continuum, against sine-Gordon's 2 sin(pi p/2), p = (pi - |chi|)/(pi + |chi|)");
    System.out.println("  rings sized to L*M = 30, 45, 68, 100; 'L -> inf' fits A + B/L + C/L^2 to the last three sizes;");
    System.out.println("  'mu -> 0' extrapolates those polynomially in mu (Neville); p implied inverts 2 sin(pi p/2)");
    double[] chis = args.length > 1 ? Arrays.stream(args[1].split(",")).mapToDouble(Double::parseDouble).toArray() : new double[]{-0.5, -1.0, -Math.PI / 2, -2.0};
    double[] mus = args.length > 2 ? Arrays.stream(args[2].split(",")).mapToDouble(Double::parseDouble).toArray() : new double[]{0.1, 0.05, 0.025};
    for (double c : chis) {
      double pc = pFromChi(c), pred = 2 * Math.sin(Math.PI * pc / 2);
      System.out.printf("  chi = %+.4f: sine-Gordon M1/M = %.5f (p = %.5f)%n", c, pred, pc);
      double[] lim = new double[mus.length];
      for (int mi = 0; mi < mus.length; mi++) {
        mu = mus[mi];
        L = 41;
        double m0 = seaStates(c, 40)[0];
        StringBuilder sb = new StringBuilder();
        double[] rs = new double[4], ts = new double[4];
        int i = 0, mv = 0;
        for (double lm : new double[]{30, 45, 68, 100}) {
          L = Math.max(41, ((int) Math.ceil(lm / m0)) | 1);
          double[] r = seaStates(c, 40);
          ts[i] = 1.0 / L; rs[i++] = r[1] / r[0]; mv = Math.max(mv, (int) r[2]);
          sb.append(String.format(" %d: %.5f;", 2 * L, r[1] / r[0]));
        }
        lim[mi] = neville(Arrays.copyOfRange(ts, 1, 4), Arrays.copyOfRange(rs, 1, 4));
        System.out.printf("    mu = %.3f, M = %.5f, N:%s L -> inf: %.5f%s%n", mu, m0, sb, lim[mi], mv > 0 ? " (" + mv + " roots change line)" : "");
      }
      double a = neville(mus, lim);
      System.out.printf("    mu -> 0: %.5f, against %.5f (%+.2f%%); p implied %.5f%n", a, pred, 100 * (a / pred - 1),
          2 / Math.PI * Math.asin(a / 2));
    }
  }

  /** The value at 0 of the polynomial through (t_i, f_i). */
  static double neville(double[] t, double[] f) {
    int n = t.length;
    double[] p = f.clone();
    for (int k = 1; k < n; k++)
      for (int i = 0; i < n - k; i++) p[i] = (t[i + k] * p[i] - t[i] * p[i + 1]) / (t[i + k] - t[i]);
    return p[0];
  }
}
