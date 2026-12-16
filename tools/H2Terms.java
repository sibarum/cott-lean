import java.util.*;

/**
 * Writes the eight numbers of CliffordMachine/Hydrogen.lean for H2 in the STO-3G basis, and compares the closed-form
 * levels proved there with a numerical diagonalization. Not part of any library, and floating point: Lean takes the
 * numbers as given.
 *
 *   java tools/H2Terms.java 1.4 5        (bond lengths in bohr)
 */
public class H2Terms {
  static final double[] EXP = {3.42525091, 0.62391373, 0.16885540}, COEF = {0.15432897, 0.53532814, 0.44463454};

  /** The Boys function of order 0. */
  static double f0(double t) {
    if (t < 1e-12) return 1;
    if (t > 35) return .5 * Math.sqrt(Math.PI / t);
    double s = 1, u = 1;
    for (int k = 1; k < 400 && u > 1e-17 * s; k++) { u *= 2 * t / (2 * k + 1); s += u; }
    return Math.exp(-t) * s;
  }

  /** g, a, b, d, e, f, h, k. */
  static double[] terms(double R) {
    double[] X = {0, R};
    double[][] S = new double[2][2], T = new double[2][2];
    double[][][][] G = new double[2][2][2][2];
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
      double p = EXP[a] + EXP[b], mu = EXP[a] * EXP[b] / p, d = X[i] - X[j], P = (EXP[a] * X[i] + EXP[b] * X[j]) / p;
      double n = COEF[a] * COEF[b] * Math.pow(4 * EXP[a] * EXP[b] / (Math.PI * Math.PI), .75) * Math.exp(-mu * d * d);
      double s = n * Math.pow(Math.PI / p, 1.5);
      S[i][j] += s;
      T[i][j] += s * mu * (3 - 2 * mu * d * d);
      for (double c : X) T[i][j] -= n * 2 * Math.PI / p * f0(p * (P - c) * (P - c));
      for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) {
        double q = EXP[x] + EXP[y], nu = EXP[x] * EXP[y] / q, e = X[u] - X[v], Q = (EXP[x] * X[u] + EXP[y] * X[v]) / q;
        double m = COEF[x] * COEF[y] * Math.pow(4 * EXP[x] * EXP[y] / (Math.PI * Math.PI), .75) * Math.exp(-nu * e * e);
        G[i][j][u][v] += n * m * 2 * Math.pow(Math.PI, 2.5) / (p * q * Math.sqrt(p + q))
            * f0(p * q / (p + q) * (P - Q) * (P - Q));
      }
    }
    // symmetry fixes the orbitals: the sum and the difference of the two atoms
    double[][] C = new double[2][2];
    for (int i = 0; i < 2; i++) {
      C[i][0] = 1 / Math.sqrt(2 * S[0][0] + 2 * S[0][1]);
      C[i][1] = (i == 0 ? 1 : -1) / Math.sqrt(2 * S[0][0] - 2 * S[0][1]);
    }
    double h1 = 0, h2 = 0, j11 = 0, j22 = 0, j12 = 0, k12 = 0;
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
      h1 += C[i][0] * C[j][0] * T[i][j];
      h2 += C[i][1] * C[j][1] * T[i][j];
      for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) {
        double g = G[i][j][u][v];
        j11 += C[i][0] * C[j][0] * C[u][0] * C[v][0] * g;
        j22 += C[i][1] * C[j][1] * C[u][1] * C[v][1] * g;
        j12 += C[i][0] * C[j][0] * C[u][1] * C[v][1] * g;
        k12 += C[i][0] * C[j][1] * C[u][0] * C[v][1] * g;
      }
    }
    return new double[] {1 / R + h1 + h2 + j11 / 4 + j22 / 4 + j12 - k12 / 2,
        -h1 / 2 - j11 / 4 - j12 / 2 + k12 / 4, -h2 / 2 - j22 / 4 - j12 / 2 + k12 / 4,
        j11 / 4, (j12 - k12) / 4, j12 / 4, j22 / 4, k12 / 4};
  }

  /** H2.levels of the Lean file. */
  static double[] levels(double[] m) {
    double g = m[0], a = m[1], b = m[2], d = m[3], e = m[4], f = m[5], h = m[6], k = m[7];
    double r = Math.sqrt((2 * a - 2 * b) * (2 * a - 2 * b) + 16 * k * k), c = g + d - 2 * e - 2 * f + h;
    double o = g - d - 2 * e + 2 * f - h, t = g - d + 2 * e - 2 * f - h, z = g + d + 2 * e + 2 * f + h;
    return new double[] {c - r, c + r, o + 4 * k, o - 4 * k, t, t, z + 2 * a + 2 * b, z - 2 * a - 2 * b,
        g + d - h + 2 * a, g + d - h + 2 * a, g + d - h - 2 * a, g + d - h - 2 * a,
        g - d + h + 2 * b, g - d + h + 2 * b, g - d + h - 2 * b, g - d + h - 2 * b};
  }

  /** The 16 x 16 matrix, from the fifteen strings. */
  static double[][] matrix(double[] m) {
    double[][] A = new double[16][16];
    int[][] z = {{0, 0}, {1, 1}, {2, 1}, {4, 2}, {8, 2}, {3, 3}, {5, 4}, {10, 4}, {9, 5}, {6, 5}, {12, 6}};
    for (int s = 0; s < 16; s++) {
      for (int[] t : z) A[s][s] += (Integer.bitCount(s & t[0]) % 2 == 0 ? 1 : -1) * m[t[1]];
      // two Y give -1 times the sign of their bits: XYYX and YXXY with +k, XXYY and YYXX with -k
      for (int[] t : new int[][] {{6, 1}, {9, 1}, {12, -1}, {3, -1}})
        A[15 ^ s][s] += -t[1] * (Integer.bitCount(s & t[0]) % 2 == 0 ? 1 : -1) * m[7];
    }
    return A;
  }

  static double[] eigenvalues(double[][] a) {
    int n = a.length;
    for (int sweep = 0; sweep < 60; sweep++) for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
      if (Math.abs(a[p][q]) < 1e-17) continue;
      double th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = (th >= 0 ? 1 : -1) / (Math.abs(th) + Math.sqrt(th * th + 1));
      double c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (int k = 0; k < n; k++) { double u = a[k][p], w = a[k][q]; a[k][p] = c * u - s * w; a[k][q] = s * u + c * w; }
      for (int k = 0; k < n; k++) { double u = a[p][k], w = a[q][k]; a[p][k] = c * u - s * w; a[q][k] = s * u + c * w; }
    }
    double[] w = new double[n];
    for (int i = 0; i < n; i++) w[i] = a[i][i];
    return w;
  }

  public static void main(String[] args) {
    String[] names = {"g", "a", "b", "d", "e", "f", "h", "k"};
    for (String s : args) {
      double[] m = terms(Double.parseDouble(s)), l = levels(m), w = eigenvalues(matrix(m));
      System.out.println("R = " + s);
      for (int i = 0; i < 8; i++) System.out.printf("  %s := %.10f%n", names[i], m[i]);
      double ground = l[0], triplet = l[4], off = 0;
      Arrays.sort(l); Arrays.sort(w);
      for (int i = 0; i < 16; i++) off = Math.max(off, Math.abs(l[i] - w[i]));
      System.out.printf("  ground %.10f, triplet above it %.10f, levels against diagonalization %.1e%n", ground, triplet - ground, off);
    }
  }
}
