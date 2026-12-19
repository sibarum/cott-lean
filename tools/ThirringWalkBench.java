import java.math.BigInteger;
import java.util.*;

/**
 * Rung 1 of the baseline (AlgebraicPhysics/docs/baseline.md), a first interaction: the Thirring walk, the 1 + 1D
 * Dirac walk with the on-site meeting exp(iχ n₀ n₁) between its two half-shifts (ThirringWalk.lean). Not part of any
 * library.
 *
 * Part 1, exact over Z[i], on qubits in Jordan–Wigner order (mode 2x + a is site x, component a). One tick:
 *   the coin fock(C) at every site; mode 0's shift as fermionic swaps; the meeting thirring(z) = diag(z̄, z̄, z̄, z)
 *   on every site's two qubits; mode 1's shift as fermionic swaps.
 * Checked, for every particle number k up to 3, against the same tick built from one-particle matrices (each stage's
 * k × k minors, the meeting as the phase z^p z̄^(N−p) for p doubly occupied sites); the two-particle sector also
 * against ThirringWalk.tick2 run directly, times z̄^(N−1); and each sector's total multiplied by exactly
 * s^k |z|^(2N) per tick (ThirringWalk.total2_tick2).
 *
 * Part 2, in floating point: bound states of two particles, compared with Bisio, D'Ariano, Perinotti and Tosini
 * (arXiv:1711.03920), who find exactly one at every total momentum. Conjugated by mode 1's shift, the tick is V·W
 * with W = S₀ C S₁ free and V = 1 + (e^{iχ} − 1)·P, P the pair on one site in different modes. At total momentum K
 * the antisymmetric pair on one site is φ, and λ = e^{−iω} is an eigenvalue of V·W on φ's cyclic space exactly when
 *   Σ_e w_e cot((ω − θ_e)/2) = −cot(χ/2),
 * the sum over the free two-particle eigenvalues e^{−iθ_e} at K with weights w_e = |⟨e|φ⟩|². A root in a gap of the
 * free continuum is a bound state. Each one found is checked by running the real-space tick on it.
 *
 * Part 3, against the continuum on the empty state: two Dirac particles of mass m whose moving components take the
 * phase e^{iχ} when they cross have one bound state, at −sgn(χ)·√(M² + K²) with M = 2m|sin(χ/2)|, decaying at
 * m·cos(χ/2) (derived in baseline.md). The walk at m = μ → 0, K = κμ, is compared on energy and rms distance.
 *
 *   java tools/ThirringWalkBench.java [N] [ticks]          (defaults 4 and 4)
 */
public class ThirringWalkBench {

  // ===================================================================== part 1: exact

  record G(BigInteger re, BigInteger im) {
    static final G ZERO = of(0, 0), ONE = of(1, 0);
    static G of(long re, long im) { return new G(BigInteger.valueOf(re), BigInteger.valueOf(im)); }
    G add(G o) { return new G(re.add(o.re), im.add(o.im)); }
    G neg() { return new G(re.negate(), im.negate()); }
    G conj() { return new G(re, im.negate()); }
    G mul(G o) { return new G(re.multiply(o.re).subtract(im.multiply(o.im)), re.multiply(o.im).add(im.multiply(o.re))); }
    G pow(int k) { G r = ONE; for (int i = 0; i < k; i++) r = r.mul(this); return r; }
    BigInteger norm() { return re.multiply(re).add(im.multiply(im)); }
  }

  static int N, M;
  static G[][] coin;
  static G zz;
  static long gCoin, gMeet, gSwap;
  static boolean mutant;

  static G[] applyFock(G[] psi, int q) {
    G[] out = new G[psi.length];
    Arrays.fill(out, G.ZERO);
    G det = coin[0][0].mul(coin[1][1]).add(coin[0][1].mul(coin[1][0]).neg());
    for (int s = 0; s < psi.length; s++) {
      if (psi[s].equals(G.ZERO)) continue;
      int b0 = (s >> q) & 1, b1 = (s >> (q + 1)) & 1, rest = s & ~(3 << q);
      if (b0 == 0 && b1 == 0) out[s] = out[s].add(psi[s]);
      else if (b0 == 1 && b1 == 1) out[s] = out[s].add(det.mul(psi[s]));
      else {
        int c = b0 == 1 ? 0 : 1;
        int s0 = rest | (1 << q), s1 = rest | (1 << (q + 1));
        out[s0] = out[s0].add(coin[0][c].mul(psi[s]));
        out[s1] = out[s1].add(coin[1][c].mul(psi[s]));
      }
    }
    return out;
  }

  /** thirring(z) on qubits q, q + 1. */
  static G[] applyMeet(G[] psi, int q) {
    G[] out = new G[psi.length];
    for (int s = 0; s < psi.length; s++) out[s] = (((s >> q) & 3) == 3 ? zz : zz.conj()).mul(psi[s]);
    return out;
  }

  static G[] applyFswap(G[] psi, int q) {
    G[] out = new G[psi.length];
    for (int s = 0; s < psi.length; s++) {
      int b0 = (s >> q) & 1, b1 = (s >> (q + 1)) & 1;
      int t = (s & ~(3 << q)) | (b1 << q) | (b0 << (q + 1));
      out[t] = b0 == 1 && b1 == 1 && !mutant ? psi[s].neg() : psi[s];
    }
    return out;
  }

  /** Where each mode goes when only mode a moves, by d sites. */
  static int[] dest(int a, int d) {
    int[] dst = new int[M];
    for (int x = 0; x < N; x++) for (int b = 0; b < 2; b++)
      dst[2 * x + b] = b == a ? 2 * (((x + d) % N + N) % N) + b : 2 * x + b;
    return dst;
  }

  static List<Integer> swaps(int[] dst) {
    int[] slot = new int[M];
    for (int k = 0; k < M; k++) slot[k] = k;
    List<Integer> sw = new ArrayList<>();
    for (boolean moved = true; moved; ) {
      moved = false;
      for (int k = 0; k + 1 < M; k++)
        if (dst[slot[k]] > dst[slot[k + 1]]) {
          int t = slot[k]; slot[k] = slot[k + 1]; slot[k + 1] = t;
          sw.add(k);
          moved = true;
        }
    }
    return sw;
  }

  static G[] tick(G[] psi, List<Integer> sw0, List<Integer> sw1) {
    for (int x = 0; x < N; x++) { psi = applyFock(psi, 2 * x); gCoin++; }
    for (int k : sw0) { psi = applyFswap(psi, k); gSwap++; }
    for (int x = 0; x < N; x++) { psi = applyMeet(psi, 2 * x); gMeet++; }
    for (int k : sw1) { psi = applyFswap(psi, k); gSwap++; }
    return psi;
  }

  // ---- the same tick from one-particle matrices

  static G[][] coinMatrix() {
    G[][] U = new G[M][M];
    for (G[] r : U) Arrays.fill(r, G.ZERO);
    for (int x = 0; x < N; x++) for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) U[2 * x + i][2 * x + j] = coin[i][j];
    return U;
  }

  static G[][] permMatrix(int[] dst) {
    G[][] U = new G[M][M];
    for (G[] r : U) Arrays.fill(r, G.ZERO);
    for (int k = 0; k < M; k++) U[dst[k]][k] = G.ONE;
    return U;
  }

  static G det(G[][] A, int[] rows, int[] cols) {
    int k = rows.length;
    if (k == 0) return G.ONE;
    G s = G.ZERO;
    for (int c = 0; c < k; c++) {
      if (A[rows[0]][cols[c]].equals(G.ZERO)) continue;
      int[] r2 = Arrays.copyOfRange(rows, 1, k), c2 = new int[k - 1];
      for (int i = 0, j = 0; i < k; i++) if (i != c) c2[j++] = cols[i];
      G t = A[rows[0]][cols[c]].mul(det(A, r2, c2));
      s = s.add(c % 2 == 0 ? t : t.neg());
    }
    return s;
  }

  static int[] bits(int s) {
    int[] b = new int[Integer.bitCount(s)];
    for (int j = 0, i = 0; j < M; j++) if ((s >> j & 1) == 1) b[i++] = j;
    return b;
  }

  static G[] minors(G[][] A, G[] v) {
    G[] out = new G[v.length];
    Arrays.fill(out, G.ZERO);
    for (int S = 0; S < v.length; S++) {
      int k = Integer.bitCount(S);
      if (k > 3) continue;
      for (int T = 0; T < v.length; T++)
        if (Integer.bitCount(T) == k && !v[T].equals(G.ZERO)) out[S] = out[S].add(det(A, bits(S), bits(T)).mul(v[T]));
    }
    return out;
  }

  static G[] meetPhases(G[] v) {
    G[] out = new G[v.length];
    for (int S = 0; S < v.length; S++) {
      int p = 0;
      for (int x = 0; x < N; x++) if (((S >> 2 * x) & 3) == 3) p++;
      out[S] = zz.pow(p).mul(zz.conj().pow(N - p)).mul(v[S]);
    }
    return out;
  }

  // ---- ThirringWalk.tick2, first quantized

  static G[][] tick2(G[][] P) {
    G[][] A = new G[M][M], B = new G[M][M];
    // coin2
    for (int a = 0; a < M; a++) for (int b = 0; b < M; b++) {
      G s = G.ZERO;
      for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++)
        s = s.add(coin[a % 2][i].mul(coin[b % 2][j]).mul(P[2 * (a / 2) + i][2 * (b / 2) + j]));
      A[a][b] = s;
    }
    // mv sh0, then meet, then mv sh1, all in pull form
    int[] sh0 = {1, 0}, sh1 = {0, -1};
    for (int a = 0; a < M; a++) for (int b = 0; b < M; b++) {
      int x = a / 2, i = a % 2, y = b / 2, j = b % 2;
      int x1 = ((x + sh1[i]) % N + N) % N, y1 = ((y + sh1[j]) % N + N) % N;   // after mv sh1
      G phase = x1 == y1 && i != j ? zz : zz.conj();                             // meet
      int x0 = (x1 + sh0[i]) % N, y0 = (y1 + sh0[j]) % N;                       // after mv sh0
      B[a][b] = phase.mul(A[2 * x0 + i][2 * y0 + j]);
    }
    return B;
  }

  static void exact(long n, long m, long zr, long zi, int ticks, Random rnd) {
    coin = new G[][]{{G.of(n, 0), G.of(0, m)}, {G.of(0, m), G.of(n, 0)}};
    zz = G.of(zr, zi);
    gCoin = gMeet = gSwap = 0;
    int[] d0 = dest(0, -1), d1 = dest(1, 1);
    List<Integer> sw0 = swaps(d0), sw1 = swaps(d1);
    G[][] C = coinMatrix(), P0 = permMatrix(d0), P1 = permMatrix(d1);
    G[] psi = new G[1 << M];
    Arrays.fill(psi, G.ZERO);
    for (int s = 0; s < psi.length; s++)
      if (Integer.bitCount(s) <= 3) psi[s] = G.of(rnd.nextInt(7) - 3, rnd.nextInt(7) - 3);
    G[] start = psi.clone(), ref = psi.clone();
    G[][] two = new G[M][M];
    for (int a = 0; a < M; a++) for (int b = 0; b < M; b++)
      two[a][b] = a < b ? start[(1 << a) | (1 << b)] : a > b ? start[(1 << a) | (1 << b)].neg() : G.ZERO;
    BigInteger s = BigInteger.valueOf(n * n + m * m), zn = zz.norm();
    boolean stagesOk = true, twoOk = true, scaleOk = true;
    for (int t = 1; t <= ticks; t++) {
      psi = tick(psi, sw0, sw1);
      ref = minors(P1, meetPhases(minors(P0, minors(C, ref))));
      two = tick2(two);
      G zbar = zz.conj().pow((N - 1) * t);
      for (int S = 0; S < psi.length; S++) {
        if (Integer.bitCount(S) > 3) continue;
        if (!ref[S].equals(psi[S])) stagesOk = false;
        if (Integer.bitCount(S) == 2) {
          int[] ab = bits(S);
          if (!zbar.mul(two[ab[0]][ab[1]]).equals(psi[S])) twoOk = false;
        }
      }
      for (int k = 0; k <= 3; k++) {
        BigInteger now = BigInteger.ZERO, then = BigInteger.ZERO;
        for (int S = 0; S < psi.length; S++) if (Integer.bitCount(S) == k) { now = now.add(psi[S].norm()); then = then.add(start[S].norm()); }
        if (!now.equals(s.pow(k * t).multiply(zn.pow(N * t)).multiply(then))) scaleOk = false;
      }
    }
    String meetKind = zi == 0 ? "matchgate, Clifford" : zr == 0 ? "CZ up to a phase: Clifford, not a matchgate"
        : "neither Clifford nor a matchgate";
    System.out.printf("  coin (%d, %d), z = %d%+di (chi = %.4f): stages %s, tick2 %s, scale s^k |z|^2N %s%n",
        n, m, zr, zi, 2 * Math.atan2(zi, zr), stagesOk ? "match" : "DIFFER", twoOk ? "matches" : "DIFFERS",
        scaleOk ? "exact" : "WRONG");
    System.out.printf("    per tick: %d coin gates, %d meeting gates (%s), %d fermionic swaps%n",
        gCoin / ticks, gMeet / ticks, meetKind, gSwap / ticks);
  }

  // ===================================================================== part 2: bound states

  record C(double re, double im) {
    static final C ZERO = new C(0, 0), ONE = new C(1, 0);
    static C exp(double a) { return new C(Math.cos(a), Math.sin(a)); }
    C add(C o) { return new C(re + o.re, im + o.im); }
    C sub(C o) { return new C(re - o.re, im - o.im); }
    C mul(C o) { return new C(re * o.re - im * o.im, re * o.im + im * o.re); }
    C mul(double a) { return new C(re * a, im * a); }
    C conj() { return new C(re, -im); }
    double abs2() { return re * re + im * im; }
  }

  static double mu;   // the mass angle: coin [cos μ, i sin μ; i sin μ, cos μ]

  /** W(p) = S₀(p)·C·S₁(p), with S₀ = diag(e^{ip}, 1) and S₁ = diag(1, e^{−ip}). */
  static C[][] wOne(double p) {
    double c = Math.cos(mu), s = Math.sin(mu);
    C e = C.exp(p), ei = C.exp(-p);
    return new C[][]{{e.mul(c), e.mul(new C(0, s)).mul(ei)}, {new C(0, s), ei.mul(c)}};
  }

  /** Eigenpairs of a 2 × 2 unitary: phases θ (eigenvalue e^{−iθ}) and unit vectors. */
  static double[] eigPhases(C[][] A) {
    C tr = A[0][0].add(A[1][1]), det = A[0][0].mul(A[1][1]).sub(A[0][1].mul(A[1][0]));
    // λ² − tr λ + det = 0
    C disc = tr.mul(tr).sub(det.mul(4));
    double r = Math.sqrt(Math.hypot(disc.re, disc.im)), a = Math.atan2(disc.im, disc.re) / 2;
    C sq = new C(r * Math.cos(a), r * Math.sin(a));
    C l1 = tr.add(sq).mul(0.5), l2 = tr.sub(sq).mul(0.5);
    return new double[]{-Math.atan2(l1.im, l1.re), -Math.atan2(l2.im, l2.re)};
  }

  static C[] eigVec(C[][] A, double th) {
    C l = C.exp(-th);
    C a = A[0][0].sub(l), b = A[0][1], c = A[1][0], d = A[1][1].sub(l);
    C[] v = b.abs2() + a.abs2() > c.abs2() + d.abs2() ? new C[]{b.mul(-1), a} : new C[]{d.mul(-1), c};
    double nn = Math.sqrt(v[0].abs2() + v[1].abs2());
    return new C[]{v[0].mul(1 / nn), v[1].mul(1 / nn)};
  }

  /** The free spectrum at total momentum K on a ring of L sites: phases θ and weights on φ. */
  static double[][] spectrum(double K, int L) {
    double[] th = new double[4 * L], w = new double[4 * L];
    double r2 = Math.sqrt(0.5);
    for (int a = 0; a < L; a++) {
      double p1 = 2 * Math.PI * a / L, p2 = K - p1;
      C[][] A = wOne(p1), B = wOne(p2);
      double[] ta = eigPhases(A), tb = eigPhases(B);
      for (int s = 0; s < 2; s++) for (int r = 0; r < 2; r++) {
        C[] u = eigVec(A, ta[s]), v = eigVec(B, tb[r]);
        // ⟨u ⊗ v | (|01⟩ − |10⟩)/√2⟩
        C amp = u[0].conj().mul(v[1].conj()).sub(u[1].conj().mul(v[0].conj())).mul(r2);
        th[4 * a + 2 * s + r] = ta[s] + tb[r];
        w[4 * a + 2 * s + r] = amp.abs2() / L;
      }
    }
    return new double[][]{th, w};
  }

  static double secular(double om, double[][] sp, double chi) {
    double S = 0;
    for (int e = 0; e < sp[0].length; e++) if (sp[1][e] > 1e-300) S += sp[1][e] / Math.tan((om - sp[0][e]) / 2);
    return S + 1 / Math.tan(chi / 2);
  }

  static double wrap(double a) { a %= 2 * Math.PI; return a < 0 ? a + 2 * Math.PI : a; }

  static double band(int s, int r, double p1, double K) {
    double c = Math.cos(mu);
    return (s == 0 ? 1 : -1) * Math.acos(c * Math.cos(p1)) + (r == 0 ? 1 : -1) * Math.acos(c * Math.cos(K - p1));
  }

  /** The extreme of one band near p, refined by golden section; sign +1 for a maximum, −1 for a minimum. */
  static double extreme(int s, int r, double K, double p, double h, double sign) {
    double g = (Math.sqrt(5) - 1) / 2, a = p - h, b = p + h;
    for (int it = 0; it < 200; it++) {
      double c = b - g * (b - a), d = a + g * (b - a);
      if (sign * band(s, r, c, K) > sign * band(s, r, d, K)) b = d; else a = c;
    }
    return band(s, r, (a + b) / 2, K);
  }

  /** Gaps of the free continuum at K, as [lo, hi]: the complement on the circle of the four bands' ranges. */
  static List<double[]> gaps(double K) {
    int R = 1 << 12;
    double h = 2 * Math.PI / R;
    List<double[]> iv = new ArrayList<>();
    for (int s = 0; s < 2; s++) for (int r = 0; r < 2; r++) {
      int amin = 0, amax = 0;
      for (int a = 1; a < R; a++) {
        if (band(s, r, a * h, K) < band(s, r, amin * h, K)) amin = a;
        if (band(s, r, a * h, K) > band(s, r, amax * h, K)) amax = a;
      }
      double lo = extreme(s, r, K, amin * h, h, -1), hi = extreme(s, r, K, amax * h, h, 1);
      if (hi - lo >= 2 * Math.PI) return new ArrayList<>();
      iv.add(new double[]{lo, hi});
    }
    // cut the circle at the first band's start and merge
    double cut = iv.get(0)[0];
    List<double[]> segs = new ArrayList<>();
    for (double[] v : iv) {
      double st = wrap(v[0] - cut), en = st + (v[1] - v[0]);
      if (en > 2 * Math.PI) { segs.add(new double[]{st, 2 * Math.PI}); segs.add(new double[]{0, en - 2 * Math.PI}); }
      else segs.add(new double[]{st, en});
    }
    segs.sort(Comparator.comparingDouble(v -> v[0]));
    List<double[]> g = new ArrayList<>();
    double reach = 0;
    for (double[] v : segs) {
      if (v[0] > reach + 1e-9) g.add(new double[]{reach + cut, v[0] + cut});
      reach = Math.max(reach, v[1]);
    }
    if (reach < 2 * Math.PI - 1e-9) g.add(new double[]{reach + cut, 2 * Math.PI + cut});
    return g;
  }

  /** Roots of the secular equation inside the gaps. */
  static List<Double> boundStates(double K, double chi, int L) {
    double[][] sp = spectrum(K, L);
    List<Double> roots = new ArrayList<>();
    for (double[] g : gaps(K)) {
      double a = g[0] + 1e-12, b = g[1] - 1e-12;
      double fa = secular(a, sp, chi), fb = secular(b, sp, chi);
      if (Math.signum(fa) == Math.signum(fb)) continue;
      for (int it = 0; it < 200; it++) {
        double c = (a + b) / 2, fc = secular(c, sp, chi);
        if (Math.signum(fc) == Math.signum(fa)) { a = c; fa = fc; } else { b = c; fb = fc; }
      }
      roots.add(wrap((a + b) / 2));
    }
    return roots;
  }

  /** The bound state in momentum space: ψ(p₁) = (W₂(p₁) − λ)^{-1} φ, then S₁ on each particle, for p₁ = 2πa/L. */
  static C[][] momState(double K, double om, int L) {
    C lam = C.exp(-om);
    double r2 = Math.sqrt(0.5);
    C[][] mom = new C[L][4];
    for (int a = 0; a < L; a++) {
      double p1 = 2 * Math.PI * a / L, p2 = K - p1;
      C[][] A = wOne(p1), B = wOne(p2);
      double[] ta = eigPhases(A), tb = eigPhases(B);
      C[] v = new C[4];
      Arrays.fill(v, C.ZERO);
      for (int s = 0; s < 2; s++) for (int r = 0; r < 2; r++) {
        C[] u = eigVec(A, ta[s]), w = eigVec(B, tb[r]);
        C amp = u[0].conj().mul(w[1].conj()).sub(u[1].conj().mul(w[0].conj())).mul(r2);
        C den = C.exp(-(ta[s] + tb[r])).sub(lam);
        C coef = amp.mul(den.conj()).mul(1 / den.abs2());
        for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) v[2 * i + j] = v[2 * i + j].add(u[i].mul(w[j]).mul(coef));
      }
      for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
        C f = C.ONE;
        if (i == 1) f = f.mul(C.exp(-p1));
        if (j == 1) f = f.mul(C.exp(-p2));
        v[2 * i + j] = v[2 * i + j].mul(f);
      }
      mom[a] = v;
    }
    return mom;
  }

  /** The rms distance between the two particles, from the relative wave function f(d) = Σ_p₁ ψ(p₁) e^{ip₁d}. */
  static double rmsRel(double K, double om, int L) {
    C[][] mom = momState(K, om, L);
    double rms = 0, nrm = 0;
    for (int d = 0; d < L; d++) {
      double wd = 0;
      for (int ij = 0; ij < 4; ij++) {
        double re = 0, im = 0;
        for (int a = 0; a < L; a++) {
          double ph = 2 * Math.PI * (long) a * d / L, cr = Math.cos(ph), sn = Math.sin(ph);
          re += mom[a][ij].re() * cr - mom[a][ij].im() * sn;
          im += mom[a][ij].re() * sn + mom[a][ij].im() * cr;
        }
        wd += re * re + im * im;
      }
      int dd = Math.min(d, L - d);
      rms += (double) dd * dd * wd;
      nrm += wd;
    }
    return Math.sqrt(rms / nrm);
  }

  /** Builds the eigenvector in real space and runs one tick of the real-space walk on it. */
  static double[] check(double K, double chi, double om, int L) {
    C lam = C.exp(-om);
    // ψ(p₁) = (W₂(p₁) − λ)^{-1} φ, via the eigenbasis; then S₁ per particle; then to real space
    C[][][][] Psi = new C[L][2][L][2];
    for (C[][][] a : Psi) for (C[][] b : a) for (C[] c : b) Arrays.fill(c, C.ZERO);
    double r2 = Math.sqrt(0.5);
    C[][] mom = new C[L][4];
    for (int a = 0; a < L; a++) {
      double p1 = 2 * Math.PI * a / L, p2 = K - p1;
      C[][] A = wOne(p1), B = wOne(p2);
      double[] ta = eigPhases(A), tb = eigPhases(B);
      C[] v = new C[4];
      Arrays.fill(v, C.ZERO);
      for (int s = 0; s < 2; s++) for (int r = 0; r < 2; r++) {
        C[] u = eigVec(A, ta[s]), w = eigVec(B, tb[r]);
        C amp = u[0].conj().mul(w[1].conj()).sub(u[1].conj().mul(w[0].conj())).mul(r2);
        C den = C.exp(-(ta[s] + tb[r])).sub(lam);
        C coef = amp.mul(den.conj()).mul(1 / den.abs2());
        for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) v[2 * i + j] = v[2 * i + j].add(u[i].mul(w[j]).mul(coef));
      }
      // S₁ on each particle: mode 1 times e^{−ip}
      for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
        C f = C.ONE;
        if (i == 1) f = f.mul(C.exp(-p1));
        if (j == 1) f = f.mul(C.exp(-p2));
        v[2 * i + j] = v[2 * i + j].mul(f);
      }
      mom[a] = v;
    }
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int a = 0; a < L; a++) {
      double p1 = 2 * Math.PI * a / L, p2 = K - p1;
      C ph = C.exp(p1 * x + p2 * y);
      for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) Psi[x][i][y][j] = Psi[x][i][y][j].add(ph.mul(mom[a][2 * i + j]));
    }
    // one real-space tick: coin, mode 0 pulled from x + 1, the meeting e^{iχ}, mode 1 pulled from x − 1
    double c = Math.cos(mu), s = Math.sin(mu);
    C[][] cn = {{new C(c, 0), new C(0, s)}, {new C(0, s), new C(c, 0)}};
    C[][][][] Out = new C[L][2][L][2];
    double res = 0, nrm = 0;
    int[] sh0 = {1, 0}, sh1 = {0, -1};
    for (int x = 0; x < L; x++) for (int i = 0; i < 2; i++) for (int y = 0; y < L; y++) for (int j = 0; j < 2; j++) {
      int x1 = ((x + sh1[i]) % L + L) % L, y1 = ((y + sh1[j]) % L + L) % L;
      C phase = x1 == y1 && i != j ? C.exp(chi) : C.ONE;
      int x0 = (x1 + sh0[i]) % L, y0 = (y1 + sh0[j]) % L;
      C sum = C.ZERO;
      for (int i2 = 0; i2 < 2; i2++) for (int j2 = 0; j2 < 2; j2++) sum = sum.add(cn[i][i2].mul(cn[j][j2]).mul(Psi[x0][i2][y0][j2]));
      Out[x][i][y][j] = phase.mul(sum);
      res += Out[x][i][y][j].sub(lam.mul(Psi[x][i][y][j])).abs2();
      nrm += Psi[x][i][y][j].abs2();
    }
    // decay: weight by relative distance
    double[] byDist = new double[L / 2 + 1];
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) {
      int d = Math.min(((x - y) % L + L) % L, ((y - x) % L + L) % L);
      for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) byDist[d] += Psi[x][i][y][j].abs2() / nrm;
    }
    double near = 0;
    for (int d = 0; d <= 4; d++) near += byDist[d];
    // the rms distance between the two particles, and the weight beyond one site
    double rms = 0, far = 0;
    for (int d = 0; d < byDist.length; d++) { rms += d * d * byDist[d]; if (d > 1) far += byDist[d]; }
    return new double[]{Math.sqrt(res / nrm), near, Math.sqrt(rms), far};
  }

  public static void main(String[] args) {
    N = args.length > 0 ? Integer.parseInt(args[0]) : 4;
    int ticks = args.length > 1 ? Integer.parseInt(args[1]) : 4;
    M = 2 * N;
    System.out.printf("Part 1. The Thirring walk on %d sites (%d qubits), %d ticks, exact over Z[i]%n", N, M, ticks);
    Random rnd = new Random(1);
    long[][] cases = {{1, 0, 1, 0}, {1, 1, 1, 1}, {3, 4, 2, 1}, {2, 1, 0, 1}, {5, 1, 3, -2}};
    for (long[] c : cases) exact(c[0], c[1], c[2], c[3], ticks, rnd);
    mutant = true;
    System.out.println("  mutant, the fermionic swap without its sign:");
    exact(3, 4, 2, 1, ticks, rnd);
    mutant = false;
    System.out.println();

    System.out.println("Part 2. Two-particle bound states (floating point), against Bisio et al.: one at every K");
    int L = 4000, Lc = 192;
    for (double m : new double[]{0.3, 0.8}) {
      mu = m;
      for (double chi : new double[]{0.05, 0.5, Math.PI / 2, 2.5, -1.0}) {
        System.out.printf("  mu = %.2f, chi = %+.3f%n", mu, chi);
        for (double K : new double[]{0, 0.4, 1.0, 1.6, 2.4, 3.0}) {
          List<Double> roots = boundStates(K, chi, L);
          StringBuilder sb = new StringBuilder();
          for (double om : roots) {
            // the check runs on a ring of Lc sites, with K rounded to that ring's momenta
            double Kc = 2 * Math.PI * Math.round(K * Lc / (2 * Math.PI)) / Lc;
            List<Double> rc = boundStates(Kc, chi, Lc);
            double best = Double.NaN, bd = 1e9;
            for (double o : rc) if (Math.abs(o - om) < bd) { bd = Math.abs(o - om); best = o; }
            double[] ck = Double.isNaN(best) ? new double[]{Double.NaN, Double.NaN, Double.NaN, Double.NaN} : check(Kc, chi, best, Lc);
            sb.append(String.format("  omega = %.5f (residual %.1e, %.3f within 4 sites, rms distance %.2f)", om, ck[0], ck[1], ck[2]));
          }
          System.out.printf("    K = %.1f: %d gap(s), %d bound state(s)%s%n", K, gaps(K).size(), roots.size(), sb);
        }
      }
    }
    System.out.println("  Bisio et al.'s molecule: at chi = -+K the bound state should sit on one site, at omega = +-K, so omega + chi = 0 mod 2 pi");
    for (double m : new double[]{0.3, 0.8}) {
      mu = m;
      for (int q : new int[]{8, 16, 30}) {
        double K = 2 * Math.PI * q / Lc;
        for (double chi : new double[]{-K, K}) {
          for (double om : boundStates(K, chi, Lc)) {
            double[] ck = check(K, chi, om, Lc);
            System.out.printf("    mu = %.2f, K = %.4f, chi = %+.4f: omega = %.5f, omega + chi mod 2 pi = %.1e, weight beyond one site %.1e "
                + "(residual %.1e)%n", mu, K, chi, om, Math.min(wrap(om + chi), 2 * Math.PI - wrap(om + chi)), ck[3], ck[0]);
          }
        }
      }
    }
    System.out.println();

    System.out.println("Part 3. Against the continuum: two Dirac particles of mass m on the empty line, whose two moving");
    System.out.println("  components take the phase e^{i chi} when they cross. Solved by hand (baseline.md): one bound state,");
    System.out.println("  at energy -sgn(chi) sqrt(M^2 + K^2) with M = 2m|sin(chi/2)|, relative decay rate m cos(chi/2), so an rms");
    System.out.println("  distance 1/(sqrt 2 m cos(chi/2)) at K = 0. Lattice: m = mu, K = kappa * mu, mu -> 0 at fixed chi.");
    double[] chis = {-2.5, -Math.PI / 2, -0.5, 0.5, Math.PI / 2, 2.5};
    for (double chi : chis) {
      System.out.printf("  chi = %+.3f: M/2m = %.5f%n", chi, Math.abs(Math.sin(chi / 2)));
      for (double m : new double[]{0.2, 0.1, 0.05, 0.025}) {
        mu = m;
        StringBuilder sb = new StringBuilder();
        for (double kap : new double[]{0, 1, 3}) {
          double K = kap * mu;
          List<Double> roots = boundStates(K, chi, L);
          double pred = -Math.signum(chi) * mu * Math.sqrt(4 * Math.pow(Math.sin(chi / 2), 2) + kap * kap);
          String cell = String.format("  kappa %.0f: %d state(s)", kap, roots.size());
          for (double om : roots) {
            double o = om > Math.PI ? om - 2 * Math.PI : om;
            cell += String.format(", omega/mu = %+.5f vs %+.5f (rel. err %.1e)", o / mu, pred / mu, Math.abs(o - pred) / Math.abs(pred));
          }
          sb.append(cell);
        }
        List<Double> r0 = boundStates(0, chi, L);
        double rms = r0.size() == 1 ? rmsRel(0, r0.get(0), L) : Double.NaN;
        double rmsPred = 1 / (Math.sqrt(2) * mu * Math.cos(chi / 2));
        System.out.printf("    mu = %.3f:%s; rms distance at K = 0: %.2f vs %.2f%n", mu, sb, rms, rmsPred);
      }
    }
  }
}
