import java.util.*;

/**
 * Rung 1 of the baseline (AlgebraicPhysics/docs/baseline.md): the Thirring walk with the lower band filled, the first
 * step toward the massive Thirring model proper. Not part of any library.
 *
 * The walk here meets on the coin's own pair: each tick is the coin and the meeting thirring(z) on a site's two modes
 * (they commute, ThirringWalk.thirring_comm_fock), then both shifts. Without the meeting the 1 + 1D walk splits into
 * two sublattices, x + t even and x + t odd, that never touch; this meeting keeps them apart. One sublattice is a ring
 * of N qubits, mode 1 at site x on qubit x and mode 0 at site x on qubit x + 1, and one tick is one layer of a
 * brickwork, on bonds (x, x + 1) with x + t even, of the gate
 *   g = fSWAP · G,  G = fock(C) · thirring:  |00⟩ → 1,  |11⟩ → −e^{iχ},  |10⟩ → i s|10⟩ + c|01⟩,  |01⟩ → c|10⟩ + i s|01⟩
 * (up to e^{−iχ/2} per gate), c = cos μ, s = sin μ. That is the fSim circuit Aleiner solved by Bethe ansatz
 * (arXiv:2107.05715) and the light-cone lattice of Destri and de Vega, whose continuum is the massive Thirring model.
 *
 * Part 1 checks the mapping: two particles run through the first-quantized walk and through the qubit brickwork agree
 * amplitude by amplitude.
 * Part 2 diagonalizes two ticks, U = U_o U_e, exactly per particle number and momentum of the translation T₂ by two
 * qubits (the symmetry U has), with E = 2ω and U = e^{−iE}. A Floquet spectrum fills the whole circle, so nothing is
 * read off by its place on it: the free vacuum (the lower band filled, E < 0), one particle added or one hole made at
 * the band edges, and the lowest particle–hole pairs at rest are built as Slater determinants at χ = 0 and followed to
 * the target χ by eigenvector overlap, each to its own eigenspace, with E unwrapped along the way. The fermion mass is
 * M = (particle + hole)/2, which cancels the chemical potential −χ the gate's |11⟩ phase adds per particle; a
 * particle–hole state ending below 2M is a bound state. The reference is the sine-Gordon breather spectrum
 * M_n = 2M sin(nπp/2), n < 1/p, with p = (π − |χ|)/(π + |χ|) on the attractive side, from γ = π/2 + |χ|/2
 * (Aleiner's tan ϕ = cot η at α = π/2, with γ = π − η for this sign of the quasi-energy).
 *
 *   java tools/FilledSeaBench.java [sizes] [masses] [couplings] [steps] [pairs]   (defaults 10,14  0.5  ∓π/2  12  6)
 */
public class FilledSeaBench {

  static int N;
  static double mu, chi;

  // ============================================================ complex helpers (re, im arrays kept flat)

  record Cx(double re, double im) {
    Cx add(Cx o) { return new Cx(re + o.re, im + o.im); }
    Cx mul(Cx o) { return new Cx(re * o.re - im * o.im, re * o.im + im * o.re); }
    Cx mul(double a) { return new Cx(re * a, im * a); }
    double abs2() { return re * re + im * im; }
    static Cx exp(double a) { return new Cx(Math.cos(a), Math.sin(a)); }
  }

  // ============================================================ the gate on qubit bitmasks

  /** One brickwork layer on bonds (j, j + 1), j ≡ par (mod 2); the wrap bond (N − 1, 0) hops with sign (−1)^{n−1}. */
  static Map<Integer, Cx> layer(Map<Integer, Cx> in, int par) {
    Map<Integer, Cx> cur = in;
    double c = Math.cos(mu), s = Math.sin(mu);
    Cx stay = new Cx(0, s), hop = new Cx(c, 0), both = Cx.exp(chi).mul(-1);
    for (int j = par; j < N; j += 2) {
      int a = j, b = (j + 1) % N;
      Map<Integer, Cx> nxt = new HashMap<>();
      for (var e : cur.entrySet()) {
        int st = e.getKey();
        Cx amp = e.getValue();
        boolean na = (st >> a & 1) == 1, nb = (st >> b & 1) == 1;
        if (!na && !nb) nxt.merge(st, amp, Cx::add);
        else if (na && nb) nxt.merge(st, amp.mul(both), Cx::add);
        else {
          nxt.merge(st, amp.mul(stay), Cx::add);
          int moved = st ^ (1 << a) ^ (1 << b);
          double sign = (b == 0 && (Integer.bitCount(st) - 1) % 2 == 1) ? -1 : 1;
          nxt.merge(moved, amp.mul(hop).mul(sign), Cx::add);
        }
      }
      cur = nxt;
    }
    return cur;
  }

  // ============================================================ part 1: the mapping, two particles

  static void mappingCheck(int ticks) {
    int M = 2 * N;
    Random rnd = new Random(7);
    // first-quantized amplitudes ψ[m1][m2], m = 2x + a, antisymmetric, on sublattice A at t = 0 (x even)
    Cx[][] psi = new Cx[M][M];
    for (Cx[] r : psi) Arrays.fill(r, new Cx(0, 0));
    for (int m1 = 0; m1 < M; m1++) for (int m2 = m1 + 1; m2 < M; m2++) {
      if ((m1 / 2) % 2 != 0 || (m2 / 2) % 2 != 0) continue;
      Cx v = new Cx(rnd.nextGaussian(), rnd.nextGaussian());
      psi[m1][m2] = v;
      psi[m2][m1] = v.mul(-1);
    }
    // the chain state, qubit q = x + 1 − a
    Map<Integer, Cx> chain = toChain(psi, 0);
    double c = Math.cos(mu), s = Math.sin(mu);
    Cx[][] coin = {{new Cx(c, 0), new Cx(0, s)}, {new Cx(0, s), new Cx(c, 0)}};
    double worst = 0, leak = 0;
    for (int t = 0; t < ticks; t++) {
      // walk: coin on both particles, the meeting e^{iχ} on a site's two modes, then both shifts
      Cx[][] out = new Cx[M][M];
      for (Cx[] r : out) Arrays.fill(r, new Cx(0, 0));
      for (int x1 = 0; x1 < N; x1++) for (int a1 = 0; a1 < 2; a1++) for (int x2 = 0; x2 < N; x2++) for (int a2 = 0; a2 < 2; a2++) {
        Cx sum = new Cx(0, 0);
        for (int b1 = 0; b1 < 2; b1++) for (int b2 = 0; b2 < 2; b2++)
          sum = sum.add(coin[a1][b1].mul(coin[a2][b2]).mul(psi[2 * x1 + b1][2 * x2 + b2]));
        if (x1 == x2 && a1 != a2) sum = sum.mul(Cx.exp(chi));
        int y1 = Math.floorMod(x1 + (a1 == 0 ? -1 : 1), N), y2 = Math.floorMod(x2 + (a2 == 0 ? -1 : 1), N);
        out[2 * y1 + a1][2 * y2 + a2] = sum;
      }
      psi = out;
      chain = layer(chain, t % 2);
      Map<Integer, Cx> ref = toChain(psi, t + 1);
      for (int m1 = 0; m1 < M; m1++) for (int m2 = 0; m2 < M; m2++)
        if (((m1 / 2 + t + 1) % 2 != 0 || (m2 / 2 + t + 1) % 2 != 0)) leak = Math.max(leak, psi[m1][m2].abs2());
      Set<Integer> keys = new HashSet<>(ref.keySet());
      keys.addAll(chain.keySet());
      for (int k : keys) {
        Cx a = ref.getOrDefault(k, new Cx(0, 0)), b = chain.getOrDefault(k, new Cx(0, 0));
        worst = Math.max(worst, Math.sqrt(new Cx(a.re() - b.re(), a.im() - b.im()).abs2()));
      }
    }
    System.out.printf("  N = %d, mu = %.2f, chi = %+.2f, %d ticks: largest amplitude difference %.1e, weight off the sublattice %.1e%n",
        N, mu, chi, ticks, worst, leak);
  }

  /** Sublattice x + t even to qubits q = x + 1 − a; the amplitude of the bitmask {q₁ < q₂} is ψ(m(q₁), m(q₂)). */
  static Map<Integer, Cx> toChain(Cx[][] psi, int t) {
    Map<Integer, Cx> st = new HashMap<>();
    int[] modeOf = new int[N];
    for (int x = 0; x < N; x++) if ((x + t) % 2 == 0) for (int a = 0; a < 2; a++) modeOf[Math.floorMod(x + 1 - a, N)] = 2 * x + a;
    for (int q1 = 0; q1 < N; q1++) for (int q2 = q1 + 1; q2 < N; q2++) {
      Cx v = psi[modeOf[q1]][modeOf[q2]];
      if (v.abs2() > 0) st.put((1 << q1) | (1 << q2), v);
    }
    return st;
  }

  // ============================================================ part 2: exact spectrum per momentum

  static int[] states;            // bitmasks with n particles
  static int[] repOf, dOf, sgnOf; // s = sgn · T₂^d · rep
  static int[] orbitLen, orbitSgn;

  /** T₂⁻¹, the translation back by two qubits: each qubit leaving through 0 to N − 1 passes the other n − 1. */
  static int tinv(int st, int[] sign) {
    for (int rep = 0; rep < 2; rep++) {
      int n = Integer.bitCount(st);
      boolean wrap = (st & 1) == 1;
      st = st >>> 1;
      if (wrap) { st |= 1 << (N - 1); if ((n - 1) % 2 == 1) sign[0] = -sign[0]; }
    }
    return st;
  }

  static void buildOrbits(int n) {
    List<Integer> list = new ArrayList<>();
    for (int st = 0; st < (1 << N); st++) if (Integer.bitCount(st) == n) list.add(st);
    states = list.stream().mapToInt(Integer::intValue).toArray();
    int S = 1 << N, H = N / 2;
    repOf = new int[S]; dOf = new int[S]; sgnOf = new int[S]; orbitLen = new int[S]; orbitSgn = new int[S];
    for (int st : states) {
      int best = st, bestM = 0, bestSg = 1, cur = st, len = 0, lenSg = 1;
      int[] sg = {1};
      for (int m = 1; m <= H; m++) {
        cur = tinv(cur, sg);
        if (cur == st && len == 0) { len = m; lenSg = sg[0]; }
        if (cur < best) { best = cur; bestM = m; bestSg = sg[0]; }
      }
      // T₂^{−m} s = τ s_m, so s = τ T₂^{m} rep
      repOf[st] = best; dOf[st] = bestM % H; sgnOf[st] = bestSg;
      if (best == st) { orbitLen[st] = len; orbitSgn[st] = lenSg; }
    }
  }

  /** The block of two ticks, U = U_o U_e, at T₂-momentum k, in the basis |r, k⟩ of allowed representatives. */
  static Cx[][] block(double k, List<Integer> reps) {
    reps.clear();
    for (int st : states) if (repOf[st] == st) {
      // T₂^{L} r = σ r; allowed iff e^{−ikL} σ = 1
      Cx ph = Cx.exp(-k * orbitLen[st]).mul(orbitSgn[st]);
      if (Math.abs(ph.re() - 1) < 1e-9) reps.add(st);
    }
    Map<Integer, Integer> idx = new HashMap<>();
    for (int i = 0; i < reps.size(); i++) idx.put(reps.get(i), i);
    int D = reps.size();
    Cx[][] Mx = new Cx[D][D];
    for (Cx[] r : Mx) Arrays.fill(r, new Cx(0, 0));
    for (int i = 0; i < D; i++) {
      int r = reps.get(i);
      Map<Integer, Cx> one = new HashMap<>();
      one.put(r, new Cx(1, 0));
      Map<Integer, Cx> w = layer(layer(one, 0), 1);
      for (var e : w.entrySet()) {
        int s = e.getKey(), rs = repOf[s];
        Integer jj = idx.get(rs);
        if (jj == null) continue;
        Cx v = e.getValue().mul(sgnOf[s]).mul(Cx.exp(k * dOf[s])).mul(Math.sqrt((double) orbitLen[r] / orbitLen[rs]));
        Mx[jj][i] = Mx[jj][i].add(v);
      }
    }
    return Mx;
  }

  /** Eigenphases θ of a unitary block (eigenvalues e^{iθ}), via the Cayley transform and a real symmetric solver. */
  // ============================================================ eigen-decomposition of a unitary block

  static final double ROT = 0.37;

  /** The Cayley transform H = i(I − rU)(I + rU)⁻¹, r = e^{i·ROT}, Hermitian with eigenvalues tan((θ + ROT)/2) for the
   *  eigenvalues e^{iθ} of U, embedded as the real symmetric [[Hr, −Hi], [Hi, Hr]]. */
  static double[][] cayley(Cx[][] U) {
    int D = U.length;
    Cx r = Cx.exp(ROT);
    double[][] Gr = new double[D][2 * D], Gi = new double[D][2 * D];
    for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) {
      Cx a = r.mul(U[j][i]);
      Gr[i][j] = (i == j ? 1 : 0) + a.re(); Gi[i][j] = a.im();
      Gr[i][D + j] = (i == j ? 1 : 0) - a.re(); Gi[i][D + j] = -a.im();
    }
    for (int col = 0; col < D; col++) {
      int piv = col;
      double best = 0;
      for (int i = col; i < D; i++) { double m = Gr[i][col] * Gr[i][col] + Gi[i][col] * Gi[i][col]; if (m > best) { best = m; piv = i; } }
      double[] t = Gr[col]; Gr[col] = Gr[piv]; Gr[piv] = t; t = Gi[col]; Gi[col] = Gi[piv]; Gi[piv] = t;
      double pr = Gr[col][col], pi = Gi[col][col], pm = pr * pr + pi * pi, ir = pr / pm, ii = -pi / pm;
      for (int j = 0; j < 2 * D; j++) { double a = Gr[col][j], b = Gi[col][j]; Gr[col][j] = a * ir - b * ii; Gi[col][j] = a * ii + b * ir; }
      double[] cr = Gr[col], ci = Gi[col];
      for (int i = 0; i < D; i++) if (i != col) {
        double fr = Gr[i][col], fi = Gi[i][col];
        if (fr == 0 && fi == 0) continue;
        double[] gr = Gr[i], gi = Gi[i];
        for (int j = col; j < 2 * D; j++) { gr[j] -= fr * cr[j] - fi * ci[j]; gi[j] -= fr * ci[j] + fi * cr[j]; }
      }
    }
    // Xᵀ is the right half: X[i][j] = G[j][D + i]; H = iX, Hermitian part
    double[][] S = new double[2 * D][2 * D];
    for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) {
      double hr = -(Gi[j][D + i] + Gi[i][D + j]) / 2, hi = (Gr[j][D + i] - Gr[i][D + j]) / 2;
      S[i][j] = hr; S[i + D][j + D] = hr; S[i][j + D] = -hi; S[i + D][j] = hi;
    }
    return S;
  }

  /** Eigenvalues d and eigenvectors (the columns of a, overwritten) of a real symmetric matrix: Householder, then QL. */
  static double[] symEig(double[][] a, boolean vectors) {
    int n = a.length;
    double[] d = new double[n], e = new double[n];
    for (int i = n - 1; i > 0; i--) {
      int l = i - 1;
      double h = 0, scale = 0;
      if (l > 0) {
        for (int k = 0; k <= l; k++) scale += Math.abs(a[i][k]);
        if (scale == 0) e[i] = a[i][l];
        else {
          for (int k = 0; k <= l; k++) { a[i][k] /= scale; h += a[i][k] * a[i][k]; }
          double f = a[i][l], g = f >= 0 ? -Math.sqrt(h) : Math.sqrt(h);
          e[i] = scale * g; h -= f * g; a[i][l] = f - g; f = 0;
          for (int j = 0; j <= l; j++) {
            if (vectors) a[j][i] = a[i][j] / h;
            g = 0;
            for (int k = 0; k <= j; k++) g += a[j][k] * a[i][k];
            for (int k = j + 1; k <= l; k++) g += a[k][j] * a[i][k];
            e[j] = g / h; f += e[j] * a[i][j];
          }
          double hh = f / (h + h);
          for (int j = 0; j <= l; j++) {
            f = a[i][j]; e[j] = g = e[j] - hh * f;
            for (int k = 0; k <= j; k++) a[j][k] -= f * e[k] + g * a[i][k];
          }
        }
      } else e[i] = a[i][l];
      d[i] = h;
    }
    d[0] = 0; e[0] = 0;
    for (int i = 0; i < n; i++) {
      if (vectors) {
        int l = i - 1;
        if (d[i] != 0) for (int j = 0; j <= l; j++) {
          double g = 0;
          for (int k = 0; k <= l; k++) g += a[i][k] * a[k][j];
          for (int k = 0; k <= l; k++) a[k][j] -= g * a[k][i];
        }
        d[i] = a[i][i]; a[i][i] = 1;
        for (int j = 0; j <= l; j++) a[j][i] = a[i][j] = 0;
      } else d[i] = a[i][i];
    }
    for (int i = 1; i < n; i++) e[i - 1] = e[i];
    e[n - 1] = 0;
    for (int l = 0; l < n; l++) {
      int iter = 0, m;
      do {
        for (m = l; m < n - 1; m++) { double dd = Math.abs(d[m]) + Math.abs(d[m + 1]); if (Math.abs(e[m]) <= 1e-15 * dd) break; }
        if (m != l) {
          if (iter++ == 60) throw new RuntimeException("no convergence");
          double g = (d[l + 1] - d[l]) / (2 * e[l]), r = Math.hypot(g, 1);
          g = d[m] - d[l] + e[l] / (g + (g >= 0 ? r : -r));
          double s = 1, c = 1, p = 0;
          int i;
          for (i = m - 1; i >= l; i--) {
            double f = s * e[i], b = c * e[i];
            e[i + 1] = r = Math.hypot(f, g);
            if (r == 0) { d[i + 1] -= p; e[m] = 0; break; }
            s = f / r; c = g / r; g = d[i + 1] - p; r = (d[i] - g) * s + 2 * c * b; d[i + 1] = g + (p = s * r); g = c * r - b;
            if (vectors) for (int k = 0; k < n; k++) { f = a[k][i + 1]; a[k][i + 1] = s * a[k][i] + c * f; a[k][i] = c * a[k][i] - s * f; }
          }
          if (r == 0 && i >= l) continue;
          d[l] -= p; e[l] = g; e[m] = 0;
        }
      } while (m != l);
    }
    return d;
  }

  static double wrapPi(double a) { a %= 2 * Math.PI; if (a > Math.PI) a -= 2 * Math.PI; if (a <= -Math.PI) a += 2 * Math.PI; return a; }

  /** All two-tick quasi-energies E (U = e^{−iE}, E = 2ω of the walk) of the n-particle block at T₂-momentum k. */
  static double[] quasi(int n, double k) {
    buildOrbitsCached(n);
    List<Integer> reps = new ArrayList<>();
    Cx[][] B = block(k, reps);
    double[] h = symEig(cayley(B), false);
    Arrays.sort(h);
    double[] E = new double[h.length / 2];
    for (int i = 0; i < E.length; i++) E[i] = wrapPi(-(2 * Math.atan(h[2 * i]) - ROT));
    return E;
  }
  static int cachedN = -1, cachedSize = -1;
  static void buildOrbitsCached(int n) { if (cachedN != n || cachedSize != N) { buildOrbits(n); cachedN = n; cachedSize = N; } }

  // ============================================================ free states as Slater determinants

  /** One-particle orbitals at T₂-momentum index j: the 2 × 2 block's eigenvectors spread over the ring, and their E. */
  static List<double[]> orbitals;   // each: {E, j, re φ(0..N−1), im φ(0..N−1)}

  static void freeOrbitals() {
    orbitals = new ArrayList<>();
    int H = N / 2;
    buildOrbitsCached(1);
    for (int j = 0; j < H; j++) {
      double k = 2 * Math.PI * j / H;
      List<Integer> reps = new ArrayList<>();
      Cx[][] B = block(k, reps);       // reps are qubit 0 and qubit 1
      double[][] S = cayley(B);
      double[] h = symEig(S, true);
      for (int col = 0; col < 4; col += 1) {
        // take one real vector of each complex pair: keep it if not parallel to one kept already
        Cx c0 = new Cx(S[0][col], S[2][col]), c1 = new Cx(S[1][col], S[3][col]);
        double E = wrapPi(-(2 * Math.atan(h[col]) - ROT));
        boolean dup = false;
        for (double[] o : orbitals) if (o[1] == j && Math.abs(wrapPi(o[0] - E)) < 1e-9) dup = true;
        if (dup) continue;
        double[] o = new double[2 + 2 * N];
        o[0] = E; o[1] = j;
        double nn = Math.sqrt(c0.abs2() + c1.abs2() ) * Math.sqrt(H);
        for (int t = 0; t < H; t++) {
          // |r, k⟩ = H^{-1/2} Σ_t e^{−ikt} T₂^t r: qubit 2t + bit carries e^{−ikt} c_bit
          Cx ph = Cx.exp(-k * t);
          Cx a0 = ph.mul(c0).mul(1 / nn), a1 = ph.mul(c1).mul(1 / nn);
          int q0 = (2 * t + Integer.numberOfTrailingZeros(reps.get(0))) % N, q1 = (2 * t + Integer.numberOfTrailingZeros(reps.get(1))) % N;
          o[2 + q0] = a0.re(); o[2 + N + q0] = a0.im();
          o[2 + q1] = a1.re(); o[2 + N + q1] = a1.im();
        }
        orbitals.add(o);
      }
    }
  }

  static Cx det(Cx[][] A) {
    int n = A.length;
    Cx[][] M = new Cx[n][];
    for (int i = 0; i < n; i++) M[i] = A[i].clone();
    Cx d = new Cx(1, 0);
    for (int c = 0; c < n; c++) {
      int p = c;
      for (int i = c + 1; i < n; i++) if (M[i][c].abs2() > M[p][c].abs2()) p = i;
      if (M[p][c].abs2() == 0) return new Cx(0, 0);
      if (p != c) { Cx[] t = M[p]; M[p] = M[c]; M[c] = t; d = d.mul(-1); }
      d = d.mul(M[c][c]);
      Cx inv = new Cx(M[c][c].re() / M[c][c].abs2(), -M[c][c].im() / M[c][c].abs2());
      for (int i = c + 1; i < n; i++) {
        Cx f = M[i][c].mul(inv);
        for (int j = c; j < n; j++) M[i][j] = M[i][j].add(f.mul(M[c][j]).mul(-1));
      }
    }
    return d;
  }

  /** The Slater determinant of the given orbitals as a vector in the block basis (real embedding), c_r = √L_r ⟨r|ψ⟩. */
  static double[] slater(List<double[]> occ, List<Integer> reps) {
    int D = reps.size(), n = occ.size();
    double[] v = new double[2 * D];
    double nrm = 0;
    for (int i = 0; i < D; i++) {
      int r = reps.get(i);
      int[] xs = new int[n];
      for (int b = 0, t = 0; b < N; b++) if ((r >> b & 1) == 1) xs[t++] = b;
      Cx[][] A = new Cx[n][n];
      for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) A[a][b] = new Cx(occ.get(a)[2 + xs[b]], occ.get(a)[2 + N + xs[b]]);
      Cx d = det(A).mul(Math.sqrt(orbitLen[r]));
      v[i] = d.re(); v[i + D] = d.im();
      nrm += d.abs2();
    }
    for (int i = 0; i < 2 * D; i++) v[i] /= Math.sqrt(nrm);
    return v;
  }

  // ============================================================ following states from χ = 0

  /** Follows the given states (real-embedded vectors in one block) from χ = 0 to target: at each step each state goes
   *  to the eigenspace it overlaps most and is replaced by its projection there. Returns {E, overlap} per state, with
   *  the smallest winning overlap seen; at χ = 0 it also returns the free residual of each start vector. */
  static double[][] follow(int n, double k, List<double[]> starts, double target, int steps, double[] freeRes) {
    buildOrbitsCached(n);
    List<Integer> reps = new ArrayList<>();
    int ns = starts.size();
    double[][] cur = starts.toArray(new double[0][]);
    double[][] out = new double[ns][2];
    for (double[] o : out) o[1] = 1;
    for (int s = 0; s <= steps; s++) {
      chi = target * s / steps;
      Cx[][] B = block(k, reps);
      double[][] S = cayley(B);
      double[] h = symEig(S, true);
      int D2 = h.length;
      double[] E = new double[D2];
      for (int i = 0; i < D2; i++) E[i] = wrapPi(-(2 * Math.atan(h[i]) - ROT));
      // clusters of equal E, each a complex eigenspace of dimension size/2
      List<List<Integer>> clusters = new ArrayList<>();
      List<Double> cE = new ArrayList<>();
      boolean[] used = new boolean[D2];
      for (int i = 0; i < D2; i++) if (!used[i]) {
        List<Integer> cl = new ArrayList<>();
        for (int j = i; j < D2; j++) if (!used[j] && Math.abs(wrapPi(E[j] - E[i])) < 1e-7) { used[j] = true; cl.add(j); }
        clusters.add(cl);
        cE.add(E[i]);
      }
      int nc = clusters.size();
      // weights: Σ over the real pair emb(u), emb(iu) of ⟨e|emb ψ⟩² is (Re⟨u|ψ⟩)² + (Im⟨u|ψ⟩)² = |⟨u|ψ⟩|²
      double[][] ov = new double[ns][D2], w = new double[ns][nc];
      for (int st = 0; st < ns; st++) {
        double[] v = cur[st];
        for (int i = 0; i < D2; i++) { double x = 0; for (int r = 0; r < D2; r++) x += S[r][i] * v[r]; ov[st][i] = x; }
        for (int c = 0; c < nc; c++) for (int j : clusters.get(c)) w[st][c] += ov[st][j] * ov[st][j];
      }
      // assign greedily by weight; after the start a cluster takes at most as many states as its complex dimension
      List<int[]> cand = new ArrayList<>();
      for (int st = 0; st < ns; st++) for (int c = 0; c < nc; c++) if (w[st][c] > 1e-3) cand.add(new int[]{st, c});
      final double[][] ww = w;
      cand.sort((a, b) -> Double.compare(ww[b[0]][b[1]], ww[a[0]][a[1]]));
      int[] pick = new int[ns], room = new int[nc];
      Arrays.fill(pick, -1);
      for (int c = 0; c < nc; c++) room[c] = s == 0 ? ns : clusters.get(c).size() / 2;
      for (int[] a : cand) if (pick[a[0]] < 0 && room[a[1]] > 0) { pick[a[0]] = a[1]; room[a[1]]--; }
      for (int st = 0; st < ns; st++) {
        int c = pick[st];
        if (c < 0) throw new RuntimeException("a followed state found no eigenspace");
        double[] vec = new double[D2];
        for (int j : clusters.get(c)) for (int r = 0; r < D2; r++) vec[r] += ov[st][j] * S[r][j];
        double nn = 0;
        for (double x : vec) nn += x * x;
        for (int r = 0; r < D2; r++) vec[r] /= Math.sqrt(nn);
        cur[st] = vec;
        double wc = w[st][c], bestE = cE.get(c);
        if (s == 0 && freeRes != null) freeRes[st] = Math.sqrt(Math.max(0, 1 - wc));
        out[st][0] = s == 0 ? bestE : out[st][0] + wrapPi(bestE - out[st][0]);   // unwrapped along the path
        if (s > 0) out[st][1] = Math.min(out[st][1], wc);
      }
    }
    return out;
  }

  static double kOf(int j) { return 2 * Math.PI * Math.floorMod(j, N / 2) / (N / 2); }

  public static void main(String[] args) {
    System.out.println("Part 1. The walk with the meeting on the coin's pair, one sublattice, against the qubit brickwork");
    for (double[] p : new double[][]{{0.3, 0.7}, {0.9, -2.0}, {0.5, Math.PI}}) {
      N = 8; mu = p[0]; chi = p[1];
      mappingCheck(6);
    }
    System.out.println();

    System.out.println("Part 2. The filled lower band, exact on rings of N qubits (one sublattice of N walk sites); energies E per two ticks");
    int[] sizes = args.length > 0 ? Arrays.stream(args[0].split(",")).mapToInt(Integer::parseInt).toArray() : new int[]{10, 14};
    double[] masses = args.length > 1 ? Arrays.stream(args[1].split(",")).mapToDouble(Double::parseDouble).toArray() : new double[]{0.5};
    double[] chis = args.length > 2 ? Arrays.stream(args[2].split(",")).mapToDouble(Double::parseDouble).toArray() : new double[]{-Math.PI / 2, Math.PI / 2};
    int steps = args.length > 3 ? Integer.parseInt(args[3]) : 12;
    int nPH = args.length > 4 ? Integer.parseInt(args[4]) : 6;
    for (int size : sizes) for (double m : masses) {
      N = size; mu = m; chi = 0;
      int half = N / 2;
      freeOrbitals();
      List<double[]> lower = new ArrayList<>(), upper = new ArrayList<>();
      for (double[] o : orbitals) (o[0] < 0 ? lower : upper).add(o);
      lower.sort(Comparator.comparingDouble(o -> o[0]));
      upper.sort(Comparator.comparingDouble(o -> o[0]));
      int jv = 0;
      double ev = 0;
      for (double[] o : lower) { jv += (int) o[1]; ev += o[0]; }
      System.out.printf("  N = %d, mu = %.3f: %d one-particle levels, %d in the lower band; band edges %.5f and %.5f%n",
          N, mu, orbitals.size(), lower.size(), lower.get(lower.size() - 1)[0], upper.get(0)[0]);
      // the lowest particle–hole pairs at the vacuum's momentum, by free excitation energy
      List<double[][]> pairs = new ArrayList<>();
      for (double[] p : upper) for (double[] h : lower) if (p[1] == h[1]) pairs.add(new double[][]{p, h});
      pairs.sort(Comparator.comparingDouble(ph -> ph[0][0] - ph[1][0]));
      pairs = pairs.subList(0, Math.min(nPH, pairs.size()));
      for (double target : chis) {
        // vacuum and particle–hole states, one block
        buildOrbitsCached(half);
        List<Integer> reps = new ArrayList<>();
        chi = 0;
        block(kOf(jv), reps);
        List<double[]> st = new ArrayList<>();
        st.add(slater(lower, reps));
        for (double[][] ph : pairs) {
          List<double[]> occ = new ArrayList<>(lower);
          occ.remove(ph[1]);
          occ.add(ph[0]);
          st.add(slater(occ, reps));
        }
        double[] res0 = new double[st.size()];
        double[][] neu = follow(half, kOf(jv), st, target, steps, res0);
        // one particle added at the bottom of the upper band, one hole at the top of the lower band
        double[] pTop = upper.get(0), hTop = lower.get(lower.size() - 1);
        buildOrbitsCached(half + 1);
        block(kOf(jv + (int) pTop[1]), reps);
        List<double[]> occP = new ArrayList<>(lower);
        occP.add(pTop);
        double[] resP = new double[1];
        double[][] par = follow(half + 1, kOf(jv + (int) pTop[1]), List.of(slater(occP, reps)), target, steps, resP);
        buildOrbitsCached(half - 1);
        block(kOf(jv - (int) hTop[1]), reps);
        List<double[]> occH = new ArrayList<>(lower);
        occH.remove(hTop);
        double[] resH = new double[1];
        double[][] hol = follow(half - 1, kOf(jv - (int) hTop[1]), List.of(slater(occH, reps)), target, steps, resH);
        double ev0 = neu[0][0];
        double mp = par[0][0] - ev0, mh = hol[0][0] - ev0, M = (mp + mh) / 2;
        double worstRes = Math.max(resP[0], resH[0]), worstOv = Math.min(par[0][1], hol[0][1]);
        for (int i = 0; i < res0.length; i++) { worstRes = Math.max(worstRes, res0[i]); worstOv = Math.min(worstOv, neu[i][1]); }
        StringBuilder sb = new StringBuilder();
        for (int i = 1; i < neu.length; i++) {
          double free = pairs.get(i - 1)[0][0] - pairs.get(i - 1)[1][0];
          sb.append(String.format(" %.4f (free %.4f)", (neu[i][0] - ev0) / M, free / (upper.get(0)[0] - lower.get(lower.size() - 1)[0])));
        }
        double p = (Math.PI - Math.abs(target)) / (Math.PI + Math.abs(target));
        StringBuilder pred = new StringBuilder();
        for (int nb = 1; nb * p < 1; nb++) pred.append(String.format(" %.4f", 2 * Math.sin(nb * Math.PI * p / 2)));
        System.out.printf("    chi = %+.4f: fermion M = %.5f (particle %.5f, hole %.5f, free %.5f); particle-hole states at rest, in units of M:%s;"
            + " breathers on the attractive side:%s  [free start residual %.1e, smallest overlap followed %.3f]%n",
            target, M, mp, mh, (upper.get(0)[0] - lower.get(lower.size() - 1)[0]) / 2, sb, pred, worstRes, worstOv);
      }
    }
  }
}
