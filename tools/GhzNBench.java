import java.util.Random;

/**
 * n records: GHZ_n with settings anywhere on the sphere, in the rotor picture of Bell correlations
 * (CliffordMachine/docs/rotors-and-bell.md, "n records").
 *
 * The source draws a random symmetry of (|0...0> + |1...1>)/sqrt 2: rotations about the axis by t_1, ..., t_n with
 * sum 0, and with probability 1/2 the half turn of all n (lambda = -1). Each record is the setting seen through its
 * photon: phase t_k + lambda*phi_k, axis part lambda*z_k, plane part w_k' = e^{it_k} w_k or e^{it_k} conj(w_k).
 *
 * n - 1 clicks are read locally, each by Malus's law against its own record's axis part (x = +1 iff
 * frac(phase/2pi) < (1 + z')/2), leaving a residual uniform in [0, 1). The remaining end j is set at the meeting. With
 * a_k = x_k z_k' over the local ends, A = prod(1 + a_k), B = prod(1 - a_k) and s = prod x_k, the product of all n
 * clicks is +1 iff u < (1 + (z_j' s (A - B) + 2 Re(w_1' ... w_n'))/(A + B))/2, u = frac(sum of the residuals), and
 * x_j = s times that fact. For n = 3 this is the meeting of GhzSphereBench, and in the plane that of GhzMeetBench.
 *
 * The target is quantum mechanics, computed from the spinor amplitudes of each outcome on the state.
 *
 * Run: java tools/GhzNBench.java [samples per setting]
 */
public class GhzNBench {

  static double frac(double v) { return v - Math.floor(v); }

  /** Settings: theta[k], phi[k]. Records: phase[k], z[k] (= lambda cos theta), s[k] (= sin theta). */
  static double[][] emit(double[] theta, double[] phi, Random rng) {
    int n = theta.length;
    int lambda = rng.nextBoolean() ? 1 : -1;
    double[] phase = new double[n], z = new double[n], s = new double[n];
    double sum = 0;
    for (int k = 0; k < n; k++) {
      double t = k < n - 1 ? 2 * Math.PI * rng.nextDouble() : -sum;
      sum += t;
      phase[k] = t + lambda * phi[k];
      z[k] = lambda * Math.cos(theta[k]);
      s[k] = Math.sin(theta[k]);
    }
    return new double[][] {phase, z, s, {lambda}};
  }

  /** Re(prod w_k') over all records. */
  static double plane(double[][] r) {
    double re = 1, im = 0;
    for (int k = 0; k < r[0].length; k++) {
      double wr = r[2][k] * Math.cos(r[0][k]), wi = r[2][k] * Math.sin(r[0][k]);
      double nr = re * wr - im * wi, ni = re * wi + im * wr;
      re = nr;
      im = ni;
    }
    return re;
  }

  /** All n clicks, end j set at the meeting. */
  static int[] clicks(double[][] r, int j) {
    int n = r[0].length;
    int[] x = new int[n];
    double A = 1, B = 1, res = 0;
    int sgn = 1;
    for (int k = 0; k < n; k++) {
      if (k == j) continue;
      double v = frac(r[0][k] / (2 * Math.PI)), p = (1 + r[1][k]) / 2;
      if (v < p) { x[k] = 1; res += p > 0 ? v / p : 0; }
      else { x[k] = -1; res += p < 1 ? (v - p) / (1 - p) : 0; }
      A *= 1 + x[k] * r[1][k];
      B *= 1 - x[k] * r[1][k];
      sgn *= x[k];
    }
    double d = A + B, f;
    if (d <= 1e-15) f = 0.5; // this pattern of local clicks never happens
    else f = Math.max(0, Math.min(1, (1 + (r[1][j] * sgn * (A - B) + 2 * plane(r)) / d) / 2));
    int fact = frac(res) < f ? 1 : -1;
    x[j] = sgn * fact;
    return x;
  }

  /** Quantum P(x) on GHZ_n: |(prod conj<0|psi_k> + prod conj<1|psi_k>)|^2 / 2, psi_k the eigen-spinor for x_k. */
  static double quantum(double[] theta, double[] phi, int[] x) {
    double ar = 1, ai = 0, br = 1, bi = 0;
    for (int k = 0; k < theta.length; k++) {
      double c = Math.cos(theta[k] / 2), s = Math.sin(theta[k] / 2);
      double a0 = x[k] > 0 ? c : s; // <0|psi>, real
      double m1 = x[k] > 0 ? s : -c; // <1|psi> = m1 e^{i phi}; conj gives e^{-i phi}
      double cr = m1 * Math.cos(phi[k]), ci = -m1 * Math.sin(phi[k]);
      ar *= a0;
      ai *= a0;
      double nr = br * cr - bi * ci, ni = br * ci + bi * cr;
      br = nr;
      bi = ni;
    }
    double re = ar + br, im = ai + bi;
    return (re * re + im * im) / 2;
  }

  static int[] outcome(int idx, int n) {
    int[] x = new int[n];
    for (int k = 0; k < n; k++) x[k] = ((idx >> (n - 1 - k)) & 1) != 0 ? 1 : -1;
    return x;
  }

  static int index(int[] x) {
    int i = 0;
    for (int v : x) i = 2 * i + (v > 0 ? 1 : 0);
    return i;
  }

  public static void main(String[] args) {
    Random rng = new Random(20261220L);
    int count = args.length > 0 ? Integer.parseInt(args[0]) : 400_000;

    System.out.println("Part 0: quantum probabilities sum to 1, and the meeting's plane product is the settings'");
    double sumErr = 0, planeErr = 0;
    for (int n = 2; n <= 8; n++) {
      for (int trial = 0; trial < 200; trial++) {
        double[] th = new double[n], ph = new double[n];
        for (int k = 0; k < n; k++) { th[k] = Math.PI * rng.nextDouble(); ph[k] = 7 * rng.nextDouble(); }
        double tot = 0;
        for (int i = 0; i < (1 << n); i++) tot += quantum(th, ph, outcome(i, n));
        sumErr = Math.max(sumErr, Math.abs(tot - 1));
        double re = 1, im = 0;
        for (int k = 0; k < n; k++) {
          double wr = Math.sin(th[k]) * Math.cos(ph[k]), wi = Math.sin(th[k]) * Math.sin(ph[k]);
          double nr = re * wr - im * wi, ni = re * wi + im * wr;
          re = nr;
          im = ni;
        }
        planeErr = Math.max(planeErr, Math.abs(plane(emit(th, ph, rng)) - re));
      }
    }
    System.out.printf("  |sum P - 1| <= %.1e, |Re prod w' - Re prod w| <= %.1e (n = 2 .. 8, 200 settings each)%n%n",
        sumErr, planeErr);

    System.out.printf("Part 1: the joint distribution of all n clicks against quantum mechanics, %d samples per setting%n",
        count);
    System.out.println("  five random settings per n, the set end chosen at random; TV = total variation distance;");
    System.out.println("  TV_noise is the same distance between two independent quantum samples of that size");
    System.out.println("   n   cells   max |P - P_q|      TV   TV_noise");
    for (int n = 2; n <= 8; n++) {
      double maxDev = 0, tv = 0, tvNoise = 0;
      for (int trial = 0; trial < 5; trial++) {
        double[] th = new double[n], ph = new double[n];
        for (int k = 0; k < n; k++) { th[k] = Math.PI * rng.nextDouble(); ph[k] = 7 * rng.nextDouble(); }
        int j = rng.nextInt(n);
        double[] p = new double[1 << n], q = new double[1 << n], cum = new double[1 << n];
        for (int m = 0; m < count; m++) p[index(clicks(emit(th, ph, rng), j))] += 1.0 / count;
        double c = 0;
        for (int i = 0; i < (1 << n); i++) { q[i] = quantum(th, ph, outcome(i, n)); c += q[i]; cum[i] = c; }
        double[] pa = new double[1 << n], pb = new double[1 << n];
        for (int m = 0; m < count; m++) {
          pa[sample(cum, rng)] += 1.0 / count;
          pb[sample(cum, rng)] += 1.0 / count;
        }
        double t = 0, tn = 0;
        for (int i = 0; i < (1 << n); i++) {
          maxDev = Math.max(maxDev, Math.abs(p[i] - q[i]));
          t += Math.abs(p[i] - q[i]) / 2;
          tn += Math.abs(pa[i] - pb[i]) / 2;
        }
        tv = Math.max(tv, t);
        tvNoise = Math.max(tvNoise, tn / Math.sqrt(2)); // one sample against exact, not two samples
      }
      System.out.printf("  %2d  %6d   %12.4f  %7.4f  %8.4f%n", n, 1 << n, maxDev, tv, tvNoise);
    }
    System.out.println();

    System.out.println("Part 2: Mermin's polynomial, every end at X (phi = 0) or Y (phi = pi/2), 20000 samples per term");
    System.out.println("  M_n = sum over settings with an even number 2m of Y's of (-1)^m <x_1 ... x_n>");
    System.out.println("   n   terms   off   M_n meeting   2^(n-1)   local bound 2^floor(n/2)   M_n all local");
    for (int n = 2; n <= 8; n++) {
      double mm = 0, ml = 0;
      int terms = 0, off = 0;
      for (int mask = 0; mask < (1 << n); mask++) {
        int ys = Integer.bitCount(mask);
        if (ys % 2 != 0) continue;
        terms++;
        int sign = (ys / 2) % 2 == 0 ? 1 : -1;
        double[] th = new double[n], ph = new double[n];
        for (int k = 0; k < n; k++) { th[k] = Math.PI / 2; ph[k] = ((mask >> k) & 1) != 0 ? Math.PI / 2 : 0; }
        double e = 0, el = 0;
        for (int m = 0; m < 20_000; m++) {
          double[][] r = emit(th, ph, rng);
          int[] x = clicks(r, n - 1);
          int prod = 1, prodL = 1;
          for (int k = 0; k < n; k++) {
            prod *= x[k];
            prodL *= Math.sin(r[0][k]) > 0 ? 1 : -1; // every click read alone, no meeting
          }
          if (prod != sign) off++;
          e += prod / 20_000.0;
          el += prodL / 20_000.0;
        }
        mm += sign * e;
        ml += sign * el;
      }
      System.out.printf("  %2d  %6d  %4d   %11.4f   %7d   %24d   %13.4f%n", n, terms, off, mm, 1 << (n - 1), 1 << (n / 2), ml);
    }
    System.out.println();

    System.out.println("Part 3: every setting on the axis, 100000 samples per n: all n clicks equal");
    for (int n = 2; n <= 8; n++) {
      double[] th = new double[n], ph = new double[n];
      for (int k = 0; k < n; k++) ph[k] = 7 * rng.nextDouble();
      int miss = 0, plus = 0;
      for (int m = 0; m < 100_000; m++) {
        int[] x = clicks(emit(th, ph, rng), rng.nextInt(n));
        boolean eq = true;
        for (int k = 1; k < n; k++) eq &= x[k] == x[0];
        if (!eq) miss++;
        if (x[0] > 0) plus++;
      }
      System.out.printf("  n = %d: not all equal in %d of 100000, all +1 in %d%n", n, miss, plus);
    }

    System.out.println();
    System.out.println("Part 4: what one end's result carries, off the plane (n = 4, end 4 set at the meeting)");
    {
      int n = 4, N = 2_000_000;
      double[] th = {0.6, 1.1, 2.3, 0.9}, ph = {0.4, -1.2, 2.0, 0.7};
      double[] exl = new double[n];
      double[][] eGiven = new double[2][n];
      double[][] pairGiven = new double[2][1];
      double[] cntL = new double[2];
      double[] margDrop = new double[1 << (n - 1)]; // results of ends 2, 3, 4 (end 1 dropped)
      for (int m = 0; m < N; m++) {
        double[][] r = emit(th, ph, rng);
        int lam = (int) r[3][0], li = lam > 0 ? 1 : 0;
        int[] x = clicks(r, n - 1);
        cntL[li]++;
        for (int k = 0; k < n; k++) { exl[k] += x[k] * lam / (double) N; eGiven[li][k] += x[k]; }
        pairGiven[li][0] += x[0] * x[1];
        margDrop[(x[1] > 0 ? 4 : 0) + (x[2] > 0 ? 2 : 0) + (x[3] > 0 ? 1 : 0)] += 1.0 / N;
      }
      System.out.println("  correlation of each result with the branch: <x_k lambda> against z_k");
      for (int k = 0; k < n; k++)
        System.out.printf("    end %d%s  <x lambda> = %7.4f   z = %7.4f%n", k + 1, k == n - 1 ? " (set)" : "      ", exl[k],
            Math.cos(th[k]));
      System.out.println("  given the branch the local results are independent: <x1 x2 | lambda> - <x1|lambda><x2|lambda>");
      for (int li = 0; li < 2; li++) {
        double c = pairGiven[li][0] / cntL[li] - (eGiven[li][0] / cntL[li]) * (eGiven[li][1] / cntL[li]);
        System.out.printf("    lambda = %+d: %8.4f%n", li > 0 ? 1 : -1, c);
      }
      double tv = 0;
      for (int i = 0; i < 8; i++) {
        int[] o = outcome(i, 3);
        double b1 = 0.5, b2 = 0.5;
        for (int k = 0; k < 3; k++) { b1 *= (1 + o[k] * Math.cos(th[k + 1])) / 2; b2 *= (1 - o[k] * Math.cos(th[k + 1])) / 2; }
        tv += Math.abs(margDrop[i] - (b1 + b2)) / 2;
      }
      System.out.printf("  ends 2, 3, 4 (the set end among them), end 1 dropped, against the branch part: TV = %.4f"
          + " (noise about %.4f)%n", tv, Math.sqrt(8.0 / N) / 2);
    }
  }

  static int sample(double[] cum, Random rng) {
    double u = rng.nextDouble() * cum[cum.length - 1];
    int lo = 0, hi = cum.length - 1;
    while (lo < hi) {
      int mid = (lo + hi) / 2;
      if (cum[mid] < u) lo = mid + 1; else hi = mid;
    }
    return lo;
  }
}
