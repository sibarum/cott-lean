import java.math.BigInteger;
import java.util.*;

/**
 * Rung 1 of the baseline (AlgebraicPhysics/docs/baseline.md): the 1 + 1D Dirac walk of many fermions as a qubit
 * circuit, checked exactly in Gaussian integers against the one-particle walk. Not part of any library.
 *
 * The circuit, one qubit per fermion mode in Jordan–Wigner order (mode 2x + a is site x, component a):
 *   1. at every site, the coin as the two-qubit gate fock(C) = 1 ⊕ C ⊕ det C (FermionWalk.fock);
 *   2. the shift, left-movers one site left and right-movers one site right, as a network of fermionic swaps
 *      (FermionWalk.fswap), found by bubble sort; on the ring the wrap-around is a chain of them.
 *
 * Checks, for every particle number k up to 3: after each tick the amplitude of an occupied set S is
 * Σ_T det(U[S, T]) · (amplitude of T) at the start, where U is the one-particle walk (DiracWalk.step) run for the
 * same ticks; the sector's total is multiplied by exactly (n² + m²)^k per tick (FermionWalk.fock_massCoin_scale,
 * total2_step2). It prints the gate ledger per tick.
 *
 *   java tools/FermionWalkBench.java [N] [ticks]          (defaults 4 and 6)
 */
public class FermionWalkBench {

  record G(BigInteger re, BigInteger im) {
    static final G ZERO = of(0, 0), ONE = of(1, 0);
    static G of(long re, long im) { return new G(BigInteger.valueOf(re), BigInteger.valueOf(im)); }
    G add(G o) { return new G(re.add(o.re), im.add(o.im)); }
    G neg() { return new G(re.negate(), im.negate()); }
    G mul(G o) { return new G(re.multiply(o.re).subtract(im.multiply(o.im)), re.multiply(o.im).add(im.multiply(o.re))); }
    BigInteger norm() { return re.multiply(re).add(im.multiply(im)); }
  }

  static int N, M;                 // sites, modes = 2N
  static G[][] coin;               // [n, i m; i m, n]
  static long gatesCoin, gatesSwap;

  // ---------- the qubit circuit ----------

  /** fock(C) on qubits q (mode 0) and q + 1 (mode 1). Qubit j of a basis state is bit j of the mask. */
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
        int c = b0 == 1 ? 0 : 1;                 // the one occupied mode
        int s0 = rest | (1 << q), s1 = rest | (1 << (q + 1));
        out[s0] = out[s0].add(coin[0][c].mul(psi[s]));
        out[s1] = out[s1].add(coin[1][c].mul(psi[s]));
      }
    }
    return out;
  }

  /** The fermionic swap of qubits q and q + 1. */
  static G[] applyFswap(G[] psi, int q) {
    G[] out = new G[psi.length];
    for (int s = 0; s < psi.length; s++) {
      int b0 = (s >> q) & 1, b1 = (s >> (q + 1)) & 1;
      int t = (s & ~(3 << q)) | (b1 << q) | (b0 << (q + 1));
      out[t] = b0 == 1 && b1 == 1 ? psi[s].neg() : psi[s];
    }
    return out;
  }

  /** The shift as adjacent swaps: slot k holds a mode; sort the slots by each mode's destination. */
  static List<Integer> shiftSwaps() {
    int[] dest = new int[M];
    for (int x = 0; x < N; x++) {
      dest[2 * x] = 2 * ((x - 1 + N) % N);
      dest[2 * x + 1] = 2 * ((x + 1) % N) + 1;
    }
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

  static G[] tick(G[] psi, List<Integer> swaps) {
    for (int x = 0; x < N; x++) { psi = applyFock(psi, 2 * x); gatesCoin++; }
    for (int k : swaps) { psi = applyFswap(psi, k); gatesSwap++; }
    return psi;
  }

  // ---------- the one-particle walk and its minors ----------

  /** One tick of DiracWalk.step as a matrix on the modes: column = from, row = to. */
  static G[][] oneTick() {
    G[][] U = new G[M][M];
    for (G[] r : U) Arrays.fill(r, G.ZERO);
    for (int x = 0; x < N; x++) {
      int from0 = (x + 1) % N, from1 = (x - 1 + N) % N;
      for (int j = 0; j < 2; j++) {
        U[2 * x][2 * from0 + j] = coin[0][j];
        U[2 * x + 1][2 * from1 + j] = coin[1][j];
      }
    }
    return U;
  }

  static G[][] mul(G[][] A, G[][] B) {
    G[][] C = new G[M][M];
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) {
      G s = G.ZERO;
      for (int k = 0; k < M; k++) s = s.add(A[i][k].mul(B[k][j]));
      C[i][j] = s;
    }
    return C;
  }

  static G det(G[][] A, int[] rows, int[] cols) {
    int k = rows.length;
    if (k == 0) return G.ONE;
    G s = G.ZERO;
    for (int c = 0; c < k; c++) {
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

  // ---------- the run ----------

  static void run(long n, long m, int ticks, Random rnd) {
    coin = new G[][]{{G.of(n, 0), G.of(0, m)}, {G.of(0, m), G.of(n, 0)}};
    gatesCoin = gatesSwap = 0;
    List<Integer> swaps = shiftSwaps();
    G[] psi = new G[1 << M];
    Arrays.fill(psi, G.ZERO);
    for (int s = 0; s < psi.length; s++)
      if (Integer.bitCount(s) <= 3) psi[s] = G.of(rnd.nextInt(7) - 3, rnd.nextInt(7) - 3);
    G[] start = psi.clone();
    G[][] U1 = oneTick(), U = new G[M][M];
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) U[i][j] = i == j ? G.ONE : G.ZERO;
    BigInteger s = BigInteger.valueOf(n * n + m * m);
    boolean amplitudesOk = true, scaleOk = true, numberOk = true;
    for (int t = 1; t <= ticks; t++) {
      psi = tick(psi, swaps);
      U = mul(U1, U);
      for (int S = 0; S < psi.length; S++) {
        int k = Integer.bitCount(S);
        if (k > 3) { if (!psi[S].equals(G.ZERO)) numberOk = false; continue; }
        G want = G.ZERO;
        for (int T = 0; T < psi.length; T++)
          if (Integer.bitCount(T) == k && !start[T].equals(G.ZERO)) want = want.add(det(U, bits(S), bits(T)).mul(start[T]));
        if (!want.equals(psi[S])) amplitudesOk = false;
      }
      for (int k = 0; k <= 3; k++) {
        BigInteger now = BigInteger.ZERO, then = BigInteger.ZERO;
        for (int S = 0; S < psi.length; S++) if (Integer.bitCount(S) == k) { now = now.add(psi[S].norm()); then = then.add(start[S].norm()); }
        if (!now.equals(s.pow(k * t).multiply(then))) scaleOk = false;
      }
    }
    boolean clifford = n * m == 0;
    System.out.printf("  n = %d, m = %d: sectors 0-3 match the one-particle walk's minors %s, scale s^k per tick %s, "
            + "no sector above 3 %s%n", n, m, amplitudesOk ? "yes" : "NO", scaleOk ? "yes" : "NO", numberOk ? "yes" : "NO");
    System.out.printf("    per tick: %d coin gates (%s), %d fermionic swaps (Clifford); all matchgates%n",
        gatesCoin / ticks, clifford ? "Clifford" : "magic", gatesSwap / ticks);
  }

  public static void main(String[] args) {
    N = args.length > 0 ? Integer.parseInt(args[0]) : 4;
    int ticks = args.length > 1 ? Integer.parseInt(args[1]) : 6;
    M = 2 * N;
    System.out.printf("The many-fermion walk on %d sites (%d qubits), %d ticks, exact over Z[i]%n", N, M, ticks);
    Random rnd = new Random(1);
    for (long[] c : new long[][]{{1, 0}, {0, 1}, {1, 1}, {2, 1}, {3, 4}}) run(c[0], c[1], ticks, rnd);
  }
}
