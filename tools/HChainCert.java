import java.io.*;
import java.util.*;

/**
 * Writes a certificate for the lowest two levels of a chain of hydrogen atoms in the STO-3G basis, for
 * CliffordMachine/Certificate.lean. Not part of any library, and floating point: its output is untrusted, and Lean
 * checks all of it except that the Hamiltonian is the molecule's.
 *
 *   java tools/HChainCert.java 4 1.8 H4Near CliffordMachine/H4Near.lean      (atoms, spacing in bohr, name, file)
 *
 * The integrals over Hartree-Fock orbitals are rounded to multiples of 3.2e-11, so that every coefficient is a whole
 * number of 1e-12 and the symmetries of the molecule stay exact.
 */
public class HChainCert {
  static final double[] EXP = {3.42525091, 0.62391373, 0.16885540}, COEF = {0.15432897, 0.53532814, 0.44463454};
  static final double UNIT = 3.2e-11;

  static double f0(double t) {
    if (t < 1e-12) return 1;
    if (t > 35) return .5 * Math.sqrt(Math.PI / t);
    double s = 1, u = 1;
    for (int k = 1; k < 400 && u > 1e-17 * s; k++) { u *= 2 * t / (2 * k + 1); s += u; }
    return Math.exp(-t) * s;
  }

  static double[][] mul(double[][] a, double[][] b) {
    int n = a.length;
    double[][] c = new double[n][n];
    for (int i = 0; i < n; i++) for (int k = 0; k < n; k++) for (int j = 0; j < n; j++) c[i][j] += a[i][k] * b[k][j];
    return c;
  }

  static double[][] transpose(double[][] a) {
    int n = a.length;
    double[][] c = new double[n][n];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) c[i][j] = a[j][i];
    return c;
  }

  /** Jacobi: the eigenvalues ascending, the eigenvectors in the columns of V. */
  static double[] eigen(double[][] m, double[][] V) {
    int n = m.length;
    double[][] a = new double[n][], W = new double[n][n];
    for (int i = 0; i < n; i++) { a[i] = m[i].clone(); W[i][i] = 1; }
    for (int sweep = 0; sweep < 60; sweep++) for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
      if (Math.abs(a[p][q]) < 1e-17) continue;
      double th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = (th >= 0 ? 1 : -1) / (Math.abs(th) + Math.sqrt(th * th + 1));
      double c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (int k = 0; k < n; k++) { double u = a[k][p], w = a[k][q]; a[k][p] = c * u - s * w; a[k][q] = s * u + c * w; }
      for (int k = 0; k < n; k++) { double u = a[p][k], w = a[q][k]; a[p][k] = c * u - s * w; a[q][k] = s * u + c * w; }
      for (int k = 0; k < n; k++) { double u = W[k][p], w = W[k][q]; W[k][p] = c * u - s * w; W[k][q] = s * u + c * w; }
    }
    Integer[] o = new Integer[n];
    for (int i = 0; i < n; i++) o[i] = i;
    Arrays.sort(o, Comparator.comparingDouble(i -> a[i][i]));
    double[] w = new double[n];
    for (int j = 0; j < n; j++) { w[j] = a[o[j]][o[j]]; for (int i = 0; i < n; i++) V[i][j] = W[i][o[j]]; }
    return w;
  }

  static double round(double v) { return Math.rint(v / UNIT) * UNIT; }

  /** Coefficients of X^x Z^z, as whole numbers of 1e-12, by x and then z. */
  static TreeMap<Integer, TreeMap<Integer, Long>> hamiltonian(int N, double R) {
    double[][] S = new double[N][N], h = new double[N][N];
    double[][][][] g = new double[N][N][N][N];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
      double p = EXP[a] + EXP[b], mu = EXP[a] * EXP[b] / p, d = (i - j) * R, P = (EXP[a] * i + EXP[b] * j) * R / p;
      double n = COEF[a] * COEF[b] * Math.pow(4 * EXP[a] * EXP[b] / (Math.PI * Math.PI), .75) * Math.exp(-mu * d * d);
      double s = n * Math.pow(Math.PI / p, 1.5);
      S[i][j] += s;
      h[i][j] += s * mu * (3 - 2 * mu * d * d);
      for (int c = 0; c < N; c++) h[i][j] -= n * 2 * Math.PI / p * f0(p * (P - c * R) * (P - c * R));
      for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) {
        double q = EXP[x] + EXP[y], nu = EXP[x] * EXP[y] / q, e = (u - v) * R, Q = (EXP[x] * u + EXP[y] * v) * R / q;
        double m = COEF[x] * COEF[y] * Math.pow(4 * EXP[x] * EXP[y] / (Math.PI * Math.PI), .75) * Math.exp(-nu * e * e);
        g[i][j][u][v] += n * m * 2 * Math.pow(Math.PI, 2.5) / (p * q * Math.sqrt(p + q)) * f0(p * q / (p + q) * (P - Q) * (P - Q));
      }
    }
    double repulsion = 0;
    for (int i = 0; i < N; i++) for (int j = 0; j < i; j++) repulsion += 1 / ((i - j) * R);
    double[][] U = new double[N][N], L = new double[N][N], D = new double[N][N], C = null;
    double[] w = eigen(S, U);
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) for (int k = 0; k < N; k++) L[i][j] += U[i][k] * U[j][k] / Math.sqrt(w[k]);
    for (int it = 0; it < 3000; it++) {
      double[][] F = new double[N][N], V = new double[N][N];
      for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        F[i][j] = h[i][j];
        for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) F[i][j] += D[u][v] * (g[i][j][u][v] - .5 * g[i][v][u][j]);
      }
      eigen(mul(mul(L, F), L), V);
      C = mul(L, V);
      double change = 0;
      for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        double s = 0;
        for (int k = 0; k < N / 2; k++) s += 2 * C[i][k] * C[j][k];
        change = Math.max(change, Math.abs(s - D[i][j]));
        D[i][j] = it == 0 ? s : .6 * D[i][j] + .4 * s;
      }
      if (change < 1e-12) break;
    }
    double[][] hm = mul(mul(transpose(C), h), C);
    double[][][][] gm = g;
    for (int r = 0; r < 4; r++) {
      double[][][][] q = new double[N][N][N][N];
      for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) for (int k = 0; k < N; k++) for (int l = 0; l < N; l++)
        for (int a = 0; a < N; a++) q[j][k][l][i] += C[a][i] * gm[a][j][k][l];
      gm = q;
    }
    // Jordan-Wigner, qubit 2p + s for orbital p and spin s; a product of X^x Z^z is kept as (x, z) and a sign
    Map<Long, Double> sum = new HashMap<>();
    sum.put(0L, round(repulsion));
    for (int p = 0; p < N; p++) for (int q = 0; q < N; q++) for (int s = 0; s < 2; s++) {
      // one representative for integrals that are equal by symmetry, so the rounding keeps them equal
      product(sum, round(hm[Math.min(p, q)][Math.max(p, q)]), new int[] {2 * p + s, 2 * q + s}, new int[] {1, -1});
      for (int r = 0; r < N; r++) for (int u = 0; u < N; u++) for (int t = 0; t < 2; t++) {
        int a = Math.min(p, q), b = Math.max(p, q), c = Math.min(r, u), d = Math.max(r, u);
        boolean swap = a > c || (a == c && b > d);
        double v = round(swap ? gm[c][d][a][b] : gm[a][b][c][d]);
        product(sum, .5 * v, new int[] {2 * p + s, 2 * r + t, 2 * u + t, 2 * q + s}, new int[] {1, 1, -1, -1});
      }
    }
    TreeMap<Integer, TreeMap<Integer, Long>> out = new TreeMap<>();
    sum.forEach((k, v) -> {
      long c = Math.round(v * 1e12);
      if (Math.abs(v * 1e12 - c) > 1e-2) throw new RuntimeException("not a whole number of 1e-12: " + v);
      if (c != 0) out.computeIfAbsent((int) (k >> 32), x -> new TreeMap<>()).put((int) (long) (k & 0xffffffffL), c);
    });
    return out;
  }

  /** Adds v times a product of ladder operators; kind 1 creates and -1 annihilates. */
  static void product(Map<Long, Double> sum, double v, int[] at, int[] kind) {
    if (v == 0) return;
    int m = at.length;
    for (int choice = 0; choice < 1 << m; choice++) {
      int x = 0, z = 0;
      double c = v;
      for (int i = 0; i < m; i++) {
        int b = 1 << at[i], zi = (b - 1) | ((choice >> i & 1) == 1 ? b : 0);
        c *= .5 * ((choice >> i & 1) == 1 ? kind[i] : 1);
        if (Integer.bitCount(z & b) % 2 == 1) c = -c;
        x ^= b;
        z ^= zi;
      }
      sum.merge((long) x << 32 | z, c, Double::sum);
    }
  }

  static String ints(long[] a) {
    StringBuilder s = new StringBuilder("[");
    for (int i = 0; i < a.length; i++) s.append(i == 0 ? "" : ", ").append(a[i]);
    return s.append("]").toString();
  }

  /** A table read by binary digits, lowest first; the subtrees of 16 are definitions of their own. */
  static String tree(List<String> items, String none, int at, int step, int size) {
    if (step >= size) return ".leaf " + (at < items.size() ? items.get(at) : none);
    return ".node (" + tree(items, none, at, 2 * step, size) + ") (" + tree(items, none, at + step, 2 * step, size) + ")";
  }

  static void table(PrintWriter o, String doc, String name, String type, String none, List<String> items) {
    int size = 1;
    while (size < items.size()) size *= 2;
    int parts = Math.max(1, size / 16);
    for (int i = 0; i < parts; i++) {
      wrap(o, "/-- Part of `" + name + "`. -/\ndef " + name + "_" + i + " : Table " + type + " :=", tree(items, none, i, parts, size));
    }
    wrap(o, "/-- " + doc + " -/\ndef " + name + " : Table " + type + " :=", top(name, 0, 1, parts));
  }

  static String top(String name, int at, int step, int parts) {
    if (step >= parts) return name + "_" + at;
    return ".node (" + top(name, at, 2 * step, parts) + ") (" + top(name, at + step, 2 * step, parts) + ")";
  }

  static void wrap(PrintWriter o, String head, String body) {
    o.print(head);
    int col = 200;
    for (String w : body.split("(?<= )")) {
      if (col + w.length() > 116) { o.print("\n  "); col = 2; }
      o.print(w);
      col += w.length();
    }
    o.println("\n");
  }

  /** Breaks a list into lines. */
  static void list(PrintWriter o, String head, List<String> items) {
    o.print(head + " [");
    int col = 200;
    for (int i = 0; i < items.size(); i++) {
      String s = items.get(i) + (i + 1 < items.size() ? ", " : "]");
      for (String w : s.split("(?<= )")) {
        if (col + w.length() > 116) { o.print("\n  "); col = 2; }
        o.print(w);
        col += w.length();
      }
    }
    o.println("\n");
  }

  /** Columns of R with R^T R = A + w w^T - lambda - slack, block by block, as whole numbers of 1e-10. */
  static List<String> columns(double[][] A, double[] w, double lambda, List<List<Integer>> blocks) {
    String[] out = new String[A.length];
    for (List<Integer> b : blocks) {
      int m = b.size();
      double[][] r = new double[m][m];
      for (int j = 0; j < m; j++) for (int i = 0; i <= j; i++) {
        double s = A[b.get(i)][b.get(j)] + w[b.get(i)] * w[b.get(j)] - (i == j ? lambda + 5e-8 : 0);
        for (int k = 0; k < i; k++) s -= r[k][i] * r[k][j];
        if (i == j && s <= 0) throw new RuntimeException("not positive: pivot " + s);
        r[i][j] = i == j ? Math.sqrt(s) : s / r[i][i];
      }
      for (int j = 0; j < m; j++) {
        long[] c = new long[j + 1];
        for (int i = 0; i <= j; i++) c[i] = Math.round(r[i][j] * 1e10);
        out[b.get(j)] = ints(c);
      }
    }
    return Arrays.asList(out);
  }

  public static void main(String[] args) throws IOException {
    int atoms = Integer.parseInt(args[0]), n = 2 * atoms, N = 1 << n;
    double R = Double.parseDouble(args[1]);
    String name = args[2];
    var H = hamiltonian(atoms, R);
    double[][] A = new double[N][N];
    H.forEach((x, l) -> { for (int b = 0; b < N; b++) { long s = 0; for (var t : l.entrySet())
      s += Integer.bitCount(t.getKey() & b) % 2 == 0 ? t.getValue() : -t.getValue(); A[b ^ x][b] += s * 1e-12; } });
    // blocks: what the matrix connects
    int[] owner = new int[N];
    Arrays.fill(owner, -1);
    List<List<Integer>> blocks = new ArrayList<>();
    for (int i = 0; i < N; i++) if (owner[i] < 0) {
      List<Integer> b = new ArrayList<>(List.of(i));
      owner[i] = blocks.size();
      for (int k = 0; k < b.size(); k++) for (int j = 0; j < N; j++)
        if (owner[j] < 0 && A[b.get(k)][j] != 0) { owner[j] = blocks.size(); b.add(j); }
      Collections.sort(b);
      blocks.add(b);
    }
    List<double[]> levels = new ArrayList<>();
    double[] ground = new double[N];
    double best = 1e9;
    for (int k = 0; k < blocks.size(); k++) {
      List<Integer> b = blocks.get(k);
      int m = b.size();
      double[][] a = new double[m][m], V = new double[m][m];
      for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) a[i][j] = A[b.get(i)][b.get(j)];
      double[] w = eigen(a, V);
      for (double e : w) levels.add(new double[] {e, k});
      if (w[0] < best) { best = w[0]; Arrays.fill(ground, 0); for (int i = 0; i < m; i++) ground[b.get(i)] = V[i][0]; }
    }
    levels.sort(Comparator.comparingDouble(e -> e[0]));
    double e0 = levels.get(0)[0], e1 = levels.get(1)[0];
    int block = (int) levels.get(0)[1];
    long low = (long) Math.floor(e0 * 1e6 - .15), high = (long) Math.ceil(e0 * 1e6 + .01), next = (long) Math.floor(e1 * 1e6 - .15);
    int terms = H.values().stream().mapToInt(Map::size).sum(), largest = blocks.stream().mapToInt(List::size).max().getAsInt();
    System.out.printf("%s: %d terms, %d blocks, largest %d; lowest levels %.9f %.9f; certifying [%d, %d] and %d (1e-6)%n",
        name, terms, blocks.size(), largest, e0, e1, low, high, next);
    try (PrintWriter o = new PrintWriter(args[3], "UTF-8")) {
      o.println("import CliffordMachine.Certificate\n");
      o.printf("/-!%n# Certificate data: %d hydrogen atoms in a row, %s bohr apart%n%n", atoms, args[1]);
      o.println("Generated by `tools/HChainCert.java`, not written by hand. `" + name + ".ham` is the Hamiltonian, and everything after it\n"
          + "is untrusted: `" + name + ".levels` holds because the kernel checks it.\n-/\n");
      o.println("namespace CliffordMachine." + name + "\n\nopen Coded (Table)\n");
      List<String> l = new ArrayList<>();
      H.forEach((x, m) -> { List<String> t = new ArrayList<>(); m.forEach((z, c) -> t.add("(" + c + ", " + z + ")")); l.add("(" + x + ", [" + String.join(", ", t) + "])"); });
      list(o, "/-- The Hamiltonian: for each flip `x`, the coefficients of `X^x Z^z` in units of `10⁻¹²` hartree, with `z`. -/\ndef ham : Coded :=", l);
      List<String> ow = new ArrayList<>(), bl = new ArrayList<>(), v = new ArrayList<>(), zero = new ArrayList<>();
      for (int i = 0; i < N; i++) { ow.add("" + owner[i]); long g = Math.round(ground[i] * 1e10); v.add(g < 0 ? "(" + g + ")" : "" + g); }
      for (List<Integer> b : blocks) bl.add(b.toString());
      table(o, "The block of each basis state.", "owner", "ℕ", "0", ow);
      table(o, "The basis states of each block.", "blocks", "(List ℕ)", "[]", bl);
      table(o, "The ground state, nearly, in units of `10⁻¹⁰`.", "ground", "ℤ", "0", v);
      double[] w = new double[N];
      for (int i = 0; i < N; i++) w[i] = Math.round(ground[i] * 1e10) * 1e-10;
      table(o, "Columns of a factor for the lowest level.", "cols₀", "(List ℤ)", "[]", columns(A, new double[N], low * 1e-6, blocks));
      table(o, "Columns of a factor for the second level, with the ground state lifted.", "cols₁", "(List ℤ)", "[]", columns(A, w, next * 1e-6, blocks));
      String opts = "set_option maxHeartbeats 0 in\n-- whole-number products in the kernel, one row for each basis state\nset_option maxRecDepth 100000 in\n";
      o.println("/-- The lowest level's certificate. -/\ndef cert₀ : Coded.Cert := ⟨owner, blocks, .leaf 0, " + block + ", cols₀, " + low + "⟩\n");
      o.println("/-- The second level's certificate. -/\ndef cert₁ : Coded.Cert := ⟨owner, blocks, ground, " + block + ", cols₁, " + next + "⟩\n");
      o.println("/-- The terms are in range, each with an even number of `Y`s. -/\ntheorem good : Coded.Good " + n + " ham := by decide +kernel\n");
      o.println(opts + "theorem ok₀ : cert₀.Ok " + n + " ham := by decide +kernel\n");
      o.println(opts + "theorem ok₁ : cert₁.Ok " + n + " ham := by decide +kernel\n");
      o.println(opts + "theorem below : Coded.Below " + n + " ham ground (" + high + ") := by decide +kernel\n");
      o.printf("/-- **The lowest two levels**: exactly one eigenvalue, counted with multiplicity, lies below `%s`, and it is between%n"
          + "`%s` and `%s`. -/%n", micro(next), micro(low), micro(high));
      o.printf("theorem levels : ∃ i, (%s : ℝ) ≤ (ham.ham %d).mat_hermitian.eigenvalues i ∧%n"
          + "    (ham.ham %d).mat_hermitian.eigenvalues i ≤ %s ∧%n"
          + "    ∀ j ≠ i, (%s : ℝ) ≤ (ham.ham %d).mat_hermitian.eigenvalues j := by%n", micro(low), n, n, micro(high), micro(next), n);
      o.println("  have h := Coded.certified " + n + " ham cert₀ cert₁ ground (" + high + ") good ⟨rfl, ok₀⟩ ok₁ below (by decide)\n"
          + "  simp only [cert₀, cert₁] at h");
      o.println("  norm_num at h ⊢\n  exact h\n");
      int up = 0;
      for (int p = 0; p < atoms; p++) up |= 1 << 2 * p;
      long alone = Math.round(A[up][up] * 1e12);
      o.println("/-- **The state with every spin up is an exact level.** It is one basis state, so a search over stabilizer states can\n"
          + "end there with no residual at all, though it is not the ground state. -/\n"
          + "theorem allUp : (((" + alone + " / 10 ^ 12 : ℝ)) : ℂ) ∈ spectrum ℂ (ham.ham " + n + ").mat := by\n"
          + "  have h := Coded.mem_spectrum_of_alone good (j := " + up + ") (by norm_num) (by decide +kernel)\n"
          + "  rw [show Coded.entryK " + n + " ham " + up + " " + up + " = " + alone + " by decide +kernel] at h\n"
          + "  exact_mod_cast h\n");
      o.println("end CliffordMachine." + name);
    }
  }

  static String micro(long v) { return String.format(Locale.ROOT, "%.6f", v * 1e-6); }
}
