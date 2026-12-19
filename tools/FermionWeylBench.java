import java.math.BigInteger;
import java.util.*;

/**
 * Rung 1 of the baseline (AlgebraicPhysics/docs/baseline.md): the 3 + 1D Weyl walk of many fermions as a qubit
 * circuit, checked exactly in Gaussian integers against the one-particle walk, and the cost of its Jordan–Wigner
 * encoding. Not part of any library.
 *
 * One qubit per mode, in Jordan–Wigner order: mode 2·(x + Lx·(y + Ly·z)) + a is site (x, y, z), spin a. One tick is
 * A_x A_y A_z (WeylWalk.weyl), each axis run as FermionWeyl.ax_factor_* says: along x and y, the two-qubit gate
 * fock(V_j) on every site's spin modes, a permutation of modes (slot 0 one site down the axis, slot 1 one site up),
 * then fock(V_j†); along z the permutation alone, with the scale 2 per particle. Permutations are networks of
 * fermionic swaps, found by bubble sort, so their count is the fewest adjacent swaps that do it in this order.
 *
 * Part 1: for every particle number k up to 3, the amplitude of each occupied set S after t ticks equals
 * Σ_T det(U[S, T])·ψ(T), with U the one-particle walk built straight from A_j ψ(r) = (1 + σ_j)ψ(r + e_j) +
 * (1 − σ_j)ψ(r − e_j); and the k-particle total is multiplied by 64^k per tick.
 * Part 2: fermionic swaps per tick for each axis on L³ lattices, against the number of modes.
 *
 *   java tools/FermionWeylBench.java
 */
public class FermionWeylBench {

  record G(BigInteger re, BigInteger im) {
    static final G ZERO = of(0, 0), ONE = of(1, 0);
    static G of(long re, long im) { return new G(BigInteger.valueOf(re), BigInteger.valueOf(im)); }
    G add(G o) { return new G(re.add(o.re), im.add(o.im)); }
    G sub(G o) { return new G(re.subtract(o.re), im.subtract(o.im)); }
    G neg() { return new G(re.negate(), im.negate()); }
    G conj() { return new G(re, im.negate()); }
    G mul(G o) { return new G(re.multiply(o.re).subtract(im.multiply(o.im)), re.multiply(o.im).add(im.multiply(o.re))); }
    BigInteger norm() { return re.multiply(re).add(im.multiply(im)); }
    boolean isZero() { return re.signum() == 0 && im.signum() == 0; }
  }

  static int Lx, Ly, Lz, S, M;

  static int site(int x, int y, int z) {
    x = Math.floorMod(x, Lx); y = Math.floorMod(y, Ly); z = Math.floorMod(z, Lz);
    return x + Lx * (y + Ly * z);
  }

  static int[] xyz(int s) { return new int[]{s % Lx, (s / Lx) % Ly, s / (Lx * Ly)}; }

  static int step(int s, int axis, int d) {
    int[] c = xyz(s);
    c[axis] += d;
    return site(c[0], c[1], c[2]);
  }

  static final G I = G.of(0, 1);
  static final G[][] VX = {{G.ONE, G.ONE}, {G.ONE, G.of(-1, 0)}}, VY = {{G.ONE, I.neg()}, {G.ONE, I}};
  static final G[][] TWO = {{G.of(2, 0), G.ZERO}, {G.ZERO, G.of(2, 0)}};

  static G[][] dagger(G[][] C) { return new G[][]{{C[0][0].conj(), C[1][0].conj()}, {C[0][1].conj(), C[1][1].conj()}}; }

  // ---------- the qubit circuit ----------

  /** fock(C) on qubits q (mode 0) and q + 1 (mode 1): 1 on none, C on one, det C on two. */
  static G[] fock(G[] psi, int q, G[][] C) {
    G[] out = new G[psi.length];
    Arrays.fill(out, G.ZERO);
    G det = C[0][0].mul(C[1][1]).sub(C[0][1].mul(C[1][0]));
    for (int s = 0; s < psi.length; s++) {
      if (psi[s].isZero()) continue;
      int b0 = (s >> q) & 1, b1 = (s >> (q + 1)) & 1, rest = s & ~(3 << q);
      if (b0 == 0 && b1 == 0) out[s] = out[s].add(psi[s]);
      else if (b0 == 1 && b1 == 1) out[s] = out[s].add(det.mul(psi[s]));
      else {
        int c = b0 == 1 ? 0 : 1;
        int s0 = rest | (1 << q), s1 = rest | (1 << (q + 1));
        out[s0] = out[s0].add(C[0][c].mul(psi[s]));
        out[s1] = out[s1].add(C[1][c].mul(psi[s]));
      }
    }
    return out;
  }

  static G[] fswap(G[] psi, int q) {
    G[] out = new G[psi.length];
    for (int s = 0; s < psi.length; s++) {
      int b0 = (s >> q) & 1, b1 = (s >> (q + 1)) & 1;
      int t = (s & ~(3 << q)) | (b1 << q) | (b0 << (q + 1));
      out[t] = b0 == 1 && b1 == 1 ? psi[s].neg() : psi[s];
    }
    return out;
  }

  /** Where each mode goes along an axis: slot 0 one site down, slot 1 one site up. */
  static int[] dest(int axis) {
    int[] d = new int[M];
    for (int s = 0; s < S; s++) {
      d[2 * s] = 2 * step(s, axis, -1);
      d[2 * s + 1] = 2 * step(s, axis, 1) + 1;
    }
    return d;
  }

  static List<Integer> swapsFor(int[] dest) {
    int[] slot = new int[M];
    for (int k = 0; k < M; k++) slot[k] = k;
    List<Integer> swaps = new ArrayList<>();
    for (boolean moved = true; moved; ) {
      moved = false;
      for (int k = 0; k + 1 < M; k++)
        if (dest[slot[k]] > dest[slot[k + 1]]) {
          int t = slot[k]; slot[k] = slot[k + 1]; slot[k + 1] = t;
          swaps.add(k);
          moved = true;
        }
    }
    return swaps;
  }

  static long magicGates, cliffordSwaps;

  static G[] tick(G[] psi, List<List<Integer>> swaps) {
    for (int axis = 2; axis >= 0; axis--) {
      G[][] V = axis == 0 ? VX : VY;
      if (axis != 2) for (int s = 0; s < S; s++) { psi = fock(psi, 2 * s, V); magicGates++; }
      for (int k : swaps.get(axis)) { psi = fswap(psi, k); cliffordSwaps++; }
      if (axis != 2) for (int s = 0; s < S; s++) { psi = fock(psi, 2 * s, dagger(V)); magicGates++; }
      else for (int s = 0; s < S; s++) psi = fock(psi, 2 * s, TWO);
    }
    return psi;
  }

  // ---------- the one-particle walk, straight from A_j ----------

  /** (1 + sign·σ_axis) as a 2 × 2 matrix. */
  static G[][] proj(int axis, int sign) {
    G p = G.of(sign, 0), m = G.of(-sign, 0);
    return switch (axis) {
      case 0 -> new G[][]{{G.ONE, p}, {p, G.ONE}};
      case 1 -> new G[][]{{G.ONE, sign > 0 ? I.neg() : I}, {sign > 0 ? I : I.neg(), G.ONE}};
      default -> new G[][]{{G.of(1 + sign, 0), G.ZERO}, {G.ZERO, G.of(1 - sign, 0)}};
    };
  }

  /** A_axis as a matrix on modes: row = to, column = from. */
  static G[][] axisMatrix(int axis) {
    G[][] A = new G[M][M];
    for (G[] r : A) Arrays.fill(r, G.ZERO);
    G[][] P = proj(axis, 1), Q = proj(axis, -1);
    for (int s = 0; s < S; s++) {
      int up = step(s, axis, 1), dn = step(s, axis, -1);
      for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
        A[2 * s + a][2 * up + b] = A[2 * s + a][2 * up + b].add(P[a][b]);
        A[2 * s + a][2 * dn + b] = A[2 * s + a][2 * dn + b].add(Q[a][b]);
      }
    }
    return A;
  }

  static G[][] mul(G[][] A, G[][] B) {
    G[][] C = new G[M][M];
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) {
      G s = G.ZERO;
      for (int k = 0; k < M; k++) if (!A[i][k].isZero() && !B[k][j].isZero()) s = s.add(A[i][k].mul(B[k][j]));
      C[i][j] = s;
    }
    return C;
  }

  static G det(G[][] A, int[] rows, int[] cols) {
    int k = rows.length;
    if (k == 0) return G.ONE;
    G s = G.ZERO;
    for (int c = 0; c < k; c++) {
      if (A[rows[0]][cols[c]].isZero()) continue;
      int[] r2 = Arrays.copyOfRange(rows, 1, k), c2 = new int[k - 1];
      for (int i = 0, j = 0; i < k; i++) if (i != c) c2[j++] = cols[i];
      G t = A[rows[0]][cols[c]].mul(det(A, r2, c2));
      s = c % 2 == 0 ? s.add(t) : s.sub(t);
    }
    return s;
  }

  static int[] bits(int s) {
    int[] b = new int[Integer.bitCount(s)];
    for (int j = 0, i = 0; j < M; j++) if ((s >> j & 1) == 1) b[i++] = j;
    return b;
  }

  static void check(int lx, int ly, int lz, int ticks, Random rnd) {
    Lx = lx; Ly = ly; Lz = lz; S = lx * ly * lz; M = 2 * S;
    magicGates = cliffordSwaps = 0;
    List<List<Integer>> swaps = List.of(swapsFor(dest(0)), swapsFor(dest(1)), swapsFor(dest(2)));
    G[] psi = new G[1 << M];
    Arrays.fill(psi, G.ZERO);
    for (int s = 0; s < psi.length; s++)
      if (Integer.bitCount(s) <= 3 && rnd.nextInt(4) == 0) psi[s] = G.of(rnd.nextInt(7) - 3, rnd.nextInt(7) - 3);
    G[] start = psi.clone();
    G[][] U1 = mul(axisMatrix(0), mul(axisMatrix(1), axisMatrix(2))), U = new G[M][M];
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) U[i][j] = i == j ? G.ONE : G.ZERO;
    boolean amp = true, scale = true;
    for (int t = 1; t <= ticks; t++) {
      psi = tick(psi, swaps);
      U = mul(U1, U);
      for (int Sset = 0; Sset < psi.length; Sset++) {
        int k = Integer.bitCount(Sset);
        if (k > 3) { if (!psi[Sset].isZero()) amp = false; continue; }
        G want = G.ZERO;
        int[] rows = bits(Sset);
        for (int T = 0; T < psi.length; T++)
          if (Integer.bitCount(T) == k && !start[T].isZero()) want = want.add(det(U, rows, bits(T)).mul(start[T]));
        if (!want.equals(psi[Sset])) amp = false;
      }
      for (int k = 0; k <= 3; k++) {
        BigInteger now = BigInteger.ZERO, then = BigInteger.ZERO;
        for (int s = 0; s < psi.length; s++) if (Integer.bitCount(s) == k) { now = now.add(psi[s].norm()); then = then.add(start[s].norm()); }
        if (!now.equals(BigInteger.valueOf(64).pow(k * t).multiply(then))) scale = false;
      }
    }
    System.out.printf("  %d x %d x %d sites, %d qubits, %d ticks: sectors 0-3 match the one-particle walk's minors %s, "
        + "scale 64^k per tick %s%n", lx, ly, lz, M, ticks, amp ? "yes" : "NO", scale ? "yes" : "NO");
    System.out.printf("    per tick: %d basis-change gates (magic), %d fermionic swaps (x %d, y %d, z %d; Clifford)%n",
        magicGates / ticks, cliffordSwaps / ticks, swaps.get(0).size(), swaps.get(1).size(), swaps.get(2).size());
  }

  /** Inversions of a permutation, the fewest adjacent swaps that sort it. */
  static long inversions(int[] d) {
    long inv = 0;
    long[] bit = new long[d.length + 1];
    for (int i = d.length - 1; i >= 0; i--) {
      for (int k = d[i]; k > 0; k -= k & -k) inv += bit[k];
      for (int k = d[i] + 1; k <= d.length; k += k & -k) bit[k]++;
    }
    return inv;
  }

  public static void main(String[] args) {
    System.out.println("Part 1, the many-fermion Weyl walk as a qubit circuit, exact over Z[i]");
    Random rnd = new Random(7);
    check(3, 2, 1, 3, rnd);
    check(2, 2, 2, 3, rnd);
    check(3, 3, 1, 2, rnd);

    System.out.println("\nPart 2, fermionic swaps per tick in Jordan-Wigner order on L^3 sites (2L^3 modes)");
    System.out.println("  L   modes    x          y          z          per mode (x, y, z)");
    for (int L = 3; L <= 16; L++) {
      Lx = Ly = Lz = L; S = L * L * L; M = 2 * S;
      long ix = inversions(dest(0)), iy = inversions(dest(1)), iz = inversions(dest(2));
      System.out.printf("  %-3d %-8d %-10d %-10d %-10d %.1f, %.1f, %.1f%n", L, M, ix, iy, iz,
          (double) ix / M, (double) iy / M, (double) iz / M);
    }
  }
}
