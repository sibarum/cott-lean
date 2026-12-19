import java.math.BigInteger;
import java.util.*;

/**
 * Rung 0 of the baseline (AlgebraicPhysics/docs/baseline.md): the 1 + 1D Dirac walk of AlgebraicPhysics/DiracWalk.lean
 * against the continuum Dirac equation, at the same size and duration. Not part of any library.
 *
 * Part 1 is exact, in Gaussian integers: the walk with the mass coin [n, i·m; i·m, n] multiplies the total Σ|ψ|² by
 * exactly (n² + m²) per tick (total_step), and nothing leaves the light cone (light_cone).
 *
 * Part 2 is floating point: one wave packet, run through the walk on a ring of N sites and through the continuum
 * Dirac evolution exp(i·t·(k·σz + μ·σx)) on the same N Fourier modes, with μ = atan(m/n). It reports the overlap
 * of the two final states, and the mean position of each, for several masses and packet widths.
 *
 *   java tools/DiracWalkBench.java [N] [ticks]          (defaults 512 and 200)
 */
public class DiracWalkBench {

  // ---------- Part 1: exact ----------

  /** A Gaussian integer re + i·im. */
  record G(BigInteger re, BigInteger im) {
    static final G ZERO = new G(BigInteger.ZERO, BigInteger.ZERO);
    static G of(long re, long im) { return new G(BigInteger.valueOf(re), BigInteger.valueOf(im)); }
    G add(G o) { return new G(re.add(o.re), im.add(o.im)); }
    G mul(G o) { return new G(re.multiply(o.re).subtract(im.multiply(o.im)), re.multiply(o.im).add(im.multiply(o.re))); }
    BigInteger norm() { return re.multiply(re).add(im.multiply(im)); }
    boolean isZero() { return re.signum() == 0 && im.signum() == 0; }
  }

  /** One tick of DiracWalk.step with a = n, b = i·m: psi[x][0] moves left, psi[x][1] right. */
  static G[][] stepExact(G[][] psi, long n, long m) {
    int N = psi.length;
    G a = G.of(n, 0), b = G.of(0, m);
    G[][] out = new G[N][2];
    for (int x = 0; x < N; x++) {
      G[] r = psi[(x + 1) % N], l = psi[(x - 1 + N) % N];
      out[x][0] = a.mul(r[0]).add(b.mul(r[1]));
      out[x][1] = b.mul(l[0]).add(a.mul(l[1]));
    }
    return out;
  }

  static BigInteger total(G[][] psi) {
    BigInteger t = BigInteger.ZERO;
    for (G[] v : psi) t = t.add(v[0].norm()).add(v[1].norm());
    return t;
  }

  static void exactPart(int N, int ticks) {
    System.out.println("Part 1, exact over Z[i]: total after t ticks = (n^2 + m^2)^t * total at 0, and the light cone");
    long[][] coins = {{1, 0}, {1, 1}, {3, 4}, {5, 1}};
    for (long[] c : coins) {
      G[][] psi = new G[N][2];
      for (G[] v : psi) Arrays.fill(v, G.ZERO);
      int x0 = N / 2;
      psi[x0][0] = G.of(2, -1);
      psi[x0][1] = G.of(1, 3);
      psi[x0 + 1][1] = G.of(-1, 1);
      BigInteger t0 = total(psi), s = BigInteger.valueOf(c[0] * c[0] + c[1] * c[1]);
      boolean normOk = true, coneOk = true;
      for (int t = 1; t <= ticks; t++) {
        psi = stepExact(psi, c[0], c[1]);
        if (!total(psi).equals(s.pow(t).multiply(t0))) normOk = false;
        for (int x = 0; x < N; x++) {
          int d = Math.min(Math.abs(x - x0), Math.abs(x - x0 - 1));
          if (d > t && (!psi[x][0].isZero() || !psi[x][1].isZero())) coneOk = false;
        }
      }
      System.out.printf("  n = %d, m = %d, scale %s: total exact %s, inside light cone %s, final total has %d digits%n",
          c[0], c[1], s, normOk ? "yes" : "NO", coneOk ? "yes" : "NO", total(psi).toString().length());
    }
  }

  // ---------- Part 2: against the continuum ----------

  /** The walk in floating point, same rule as stepExact with the coin normalized: re/im arrays [x][component]. */
  static double[][][] stepFloat(double[][][] psi, double cn, double sn) {
    int N = psi.length;
    double[][][] out = new double[N][2][2];
    for (int x = 0; x < N; x++) {
      double[][] r = psi[(x + 1) % N], l = psi[(x - 1 + N) % N];
      // out0 = cn*r0 + i*sn*r1 ; out1 = i*sn*l0 + cn*l1
      out[x][0][0] = cn * r[0][0] - sn * r[1][1];
      out[x][0][1] = cn * r[0][1] + sn * r[1][0];
      out[x][1][0] = cn * l[1][0] - sn * l[0][1];
      out[x][1][1] = cn * l[1][1] + sn * l[0][0];
    }
    return out;
  }

  /** The continuum Dirac evolution exp(i·t·(k·σz + μ·σx)) applied mode by mode on the same ring. */
  static double[][][] dirac(double[][][] psi, double mu, int t) {
    int N = psi.length;
    double[][][] hat = new double[N][2][2], out = new double[N][2][2];
    for (int j = 0; j < N; j++) for (int x = 0; x < N; x++) {
      double ph = -2 * Math.PI * j * x / N, c = Math.cos(ph), s = Math.sin(ph);
      for (int a = 0; a < 2; a++) {
        hat[j][a][0] += psi[x][a][0] * c - psi[x][a][1] * s;
        hat[j][a][1] += psi[x][a][0] * s + psi[x][a][1] * c;
      }
    }
    for (int j = 0; j < N; j++) {
      double k = 2 * Math.PI * (j <= N / 2 ? j : j - N) / N, E = Math.sqrt(k * k + mu * mu);
      double co = Math.cos(t * E), si = E == 0 ? 0 : Math.sin(t * E) / E;
      // exp(i t G) = co + i si G, G = [[k, mu], [mu, -k]]
      double[] u = hat[j][0], v = hat[j][1];
      double[] gu = {k * u[0] + mu * v[0], k * u[1] + mu * v[1]}, gv = {mu * u[0] - k * v[0], mu * u[1] - k * v[1]};
      hat[j][0] = new double[]{co * u[0] - si * gu[1], co * u[1] + si * gu[0]};
      hat[j][1] = new double[]{co * v[0] - si * gv[1], co * v[1] + si * gv[0]};
    }
    for (int x = 0; x < N; x++) for (int j = 0; j < N; j++) {
      double ph = 2 * Math.PI * j * x / N, c = Math.cos(ph), s = Math.sin(ph);
      for (int a = 0; a < 2; a++) {
        out[x][a][0] += (hat[j][a][0] * c - hat[j][a][1] * s) / N;
        out[x][a][1] += (hat[j][a][0] * s + hat[j][a][1] * c) / N;
      }
    }
    return out;
  }

  static double[][][] packet(int N, double width, double k0) {
    double[][][] psi = new double[N][2][2];
    double norm = 0;
    for (int x = 0; x < N; x++) {
      double d = x - N / 2.0, env = Math.exp(-d * d / (4 * width * width));
      psi[x][1][0] = env * Math.cos(k0 * x);
      psi[x][1][1] = env * Math.sin(k0 * x);
      norm += env * env;
    }
    for (double[][] v : psi) for (double[] c : v) { c[0] /= Math.sqrt(norm); c[1] /= Math.sqrt(norm); }
    return psi;
  }

  static double overlap(double[][][] p, double[][][] q) {
    double re = 0, im = 0;
    for (int x = 0; x < p.length; x++) for (int a = 0; a < 2; a++) {
      re += p[x][a][0] * q[x][a][0] + p[x][a][1] * q[x][a][1];
      im += p[x][a][0] * q[x][a][1] - p[x][a][1] * q[x][a][0];
    }
    return re * re + im * im;
  }

  static double meanX(double[][][] p) {
    double s = 0, w = 0;
    for (int x = 0; x < p.length; x++) for (int a = 0; a < 2; a++) {
      double r = p[x][a][0] * p[x][a][0] + p[x][a][1] * p[x][a][1];
      s += r * (x - p.length / 2.0);
      w += r;
    }
    return s / w;
  }

  static void continuumPart(int N, int ticks) {
    System.out.printf("%nPart 2, against the continuum Dirac equation on the same %d modes, %d ticks%n", N, ticks);
    System.out.println("  n  m   mu=atan(m/n)  width  k0     overlap    <x> walk  <x> Dirac");
    long[][] coins = {{1, 0}, {20, 1}, {5, 1}, {2, 1}, {1, 1}};
    double[] widths = {4, 16};
    double[] k0s = {0, 0.3};
    for (long[] c : coins) {
      double s = Math.sqrt(c[0] * c[0] + c[1] * c[1]), cn = c[0] / s, sn = c[1] / s, mu = Math.atan2(c[1], c[0]);
      for (double w : widths) for (double k0 : k0s) {
        double[][][] init = packet(N, w, k0), walk = init;
        for (int t = 0; t < ticks; t++) walk = stepFloat(walk, cn, sn);
        double[][][] cont = dirac(init, mu, ticks);
        System.out.printf("  %-2d %-2d %-13.4f %-6.0f %-6.2f %-10.6f %-9.2f %-9.2f%n",
            c[0], c[1], mu, w, k0, overlap(walk, cont), meanX(walk), meanX(cont));
      }
    }
  }

  public static void main(String[] args) {
    int N = args.length > 0 ? Integer.parseInt(args[0]) : 512, ticks = args.length > 1 ? Integer.parseInt(args[1]) : 200;
    exactPart(64, 30);
    continuumPart(N, ticks);
  }
}
