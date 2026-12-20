import java.util.Random;

/**
 * A deterministic meeting for three records (GHZ), in the rotor picture of Bell correlations
 * (CliffordMachine/docs/rotors-and-bell.md, "A deterministic meeting for three records").
 *
 * The source emits three photons whose product is 1: angles t1, t2 and -(t1 + t2), drawn uniformly. Each detector
 * holds only its own setting and its own photon, and its record is the setting rotor times the photon,
 * A = exp(i(phiA + t1)), B = exp(i(phiB + t2)), C = exp(i(phiC - t1 - t2)). Comparing multiplies them, and the middle
 * drops out: ABC = exp(i(phiA + phiB + phiC)).
 *
 * The meeting draws nothing. Two clicks are read locally, each from its own record alone, as the sign of the record's
 * bivector part: x = sign Im A, y = sign Im B. The joint fact "xyz = +1" is set by comparing the records: it holds iff
 * u < <R>_0^2, where R is the rotor of ABC and u = frac((arg A^2 + arg B^2)/2pi) is read from the doubled phases,
 * which no sign flip of a photon changes. The third click is z = x y (fact ? +1 : -1).
 *
 * The target is quantum mechanics for (|000> + |111>)/sqrt 2 measured along phiA, phiB, phiC in the xy plane:
 * P(x, y, z) = (1 + xyz cos(phiA + phiB + phiC))/8.
 *
 * Run: java tools/GhzMeetBench.java
 */
public class GhzMeetBench {

  record Cx(double re, double im) {
    static Cx polar(double t) { return new Cx(Math.cos(t), Math.sin(t)); }
    Cx mul(Cx o) { return new Cx(re * o.re - im * o.im, re * o.im + im * o.re); }
    Cx neg() { return new Cx(-re, -im); }
    double arg() { return Math.atan2(im, re); }
  }

  /** A click read from one record alone: the sign of its bivector part. */
  static int click(Cx w) { return w.im > 0 ? 1 : w.im < 0 ? -1 : 0; }

  /**
   * <R>_0^2 for the rotor R = (1 + M)/|1 + M|. For |M| = 1, |1 + M|^2 = 2(1 + <M>_0), so <R>_0^2 = (1 + <M>_0)/2
   * (pSame_eq in Rotors.lean). That form is used because the rotor itself is 0/0 at M = -1, where rounding in
   * 1 + M would pick its direction at random.
   */
  static double pSame(Cx m) { return (1 + m.re) / 2; }

  /** The meeting's own number: read from the doubled phases of the first two records. */
  static double dice(Cx a, Cx b) {
    double v = (a.mul(a).arg() + b.mul(b).arg()) / (2 * Math.PI);
    return v - Math.floor(v);
  }

  /** The joint fact: +1 for "product +1", -1 otherwise. A function of the three records alone. */
  static int fact(Cx a, Cx b, Cx c) { return dice(a, b) < pSame(a.mul(b).mul(c)) ? 1 : -1; }

  /** Three clicks. scheme: which pair is read locally, "AB", "BC" or "AC"; the third is set at the meeting. */
  static int[] clicks(String scheme, Cx a, Cx b, Cx c) {
    int f = fact(a, b, c);
    return switch (scheme) {
      case "AB" -> new int[] {click(a), click(b), click(a) * click(b) * f};
      case "BC" -> new int[] {click(b) * click(c) * f, click(b), click(c)};
      case "AC" -> new int[] {click(a), click(a) * click(c) * f, click(c)};
      case "local" -> new int[] {click(a), click(b), click(c)}; // every click read alone, no meeting
      default -> throw new IllegalArgumentException(scheme);
    };
  }

  static Cx[] records(double pa, double pb, double pc, double t1, double t2) {
    return new Cx[] {Cx.polar(pa + t1), Cx.polar(pb + t2), Cx.polar(pc - t1 - t2)};
  }

  /** Counts of the eight outcomes, index (x>0)*4 + (y>0)*2 + (z>0). */
  static double[] joint(String scheme, double pa, double pb, double pc, int n, Random rng) {
    double[] p = new double[8];
    for (int i = 0; i < n; i++) {
      Cx[] r = records(pa, pb, pc, 2 * Math.PI * rng.nextDouble(), 2 * Math.PI * rng.nextDouble());
      int[] k = clicks(scheme, r[0], r[1], r[2]);
      p[(k[0] > 0 ? 4 : 0) + (k[1] > 0 ? 2 : 0) + (k[2] > 0 ? 1 : 0)] += 1.0 / n;
    }
    return p;
  }

  static double quantum(int idx, double phi) {
    int x = (idx & 4) != 0 ? 1 : -1, y = (idx & 2) != 0 ? 1 : -1, z = (idx & 1) != 0 ? 1 : -1;
    return (1 + x * y * z * Math.cos(phi)) / 8;
  }

  static double expect(double[] p, int mask) {
    double s = 0;
    for (int i = 0; i < 8; i++) {
      int v = 1;
      if ((mask & 4) != 0) v *= (i & 4) != 0 ? 1 : -1;
      if ((mask & 2) != 0) v *= (i & 2) != 0 ? 1 : -1;
      if ((mask & 1) != 0) v *= (i & 1) != 0 ? 1 : -1;
      s += v * p[i];
    }
    return s;
  }

  public static void main(String[] args) {
    Random rng = new Random(20261220L);
    int n = args.length > 0 ? Integer.parseInt(args[0]) : 400_000;
    double h = Math.PI / 2;

    System.out.println("Part 0: the middle drops out of three records");
    double worst = 0;
    for (int i = 0; i < 100_000; i++) {
      double pa = rng.nextDouble() * 7, pb = rng.nextDouble() * 7, pc = rng.nextDouble() * 7;
      Cx[] r = records(pa, pb, pc, rng.nextDouble() * 7, rng.nextDouble() * 7);
      Cx m = r[0].mul(r[1]).mul(r[2]), want = Cx.polar(pa + pb + pc);
      worst = Math.max(worst, Math.hypot(m.re - want.re, m.im - want.im));
    }
    System.out.printf("  |ABC - exp(i(phiA+phiB+phiC))| <= %.1e over 100000 draws%n%n", worst);

    System.out.printf("Part 1: the joint distribution against (1 + xyz cos(phiA+phiB+phiC))/8, %d triples per setting%n", n);
    System.out.printf("  (one standard error at p = 1/8 is %.4f)%n", Math.sqrt(7.0 / 64 / n));
    double[][] settings = {{0, 0, 0}, {0, h, h}, {0.3, 0.9, -0.4}, {1.1, 0.2, 0.7}, {2.0, -1.3, 0.5},
        {0.6, 0.6, 0.6}, {-0.8, 2.4, 1.9}, {Math.PI / 3, Math.PI / 3, Math.PI / 3}};
    for (String scheme : new String[] {"AB", "BC", "AC"}) {
      double dev = 0;
      for (double[] s : settings) {
        double[] p = joint(scheme, s[0], s[1], s[2], n, rng);
        for (int i = 0; i < 8; i++) dev = Math.max(dev, Math.abs(p[i] - quantum(i, s[0] + s[1] + s[2])));
      }
      System.out.printf("  pair %s read locally, the third set at the meeting: max |P - P_quantum| = %.4f%n", scheme, dev);
    }
    System.out.println();

    System.out.println("Part 2: singles and pairs (scheme AB): every one averages to zero, the triple to cos(sum)");
    System.out.println("    phiA   phiB   phiC     <x>     <y>     <z>    <xy>    <xz>    <yz>   <xyz>  cos(sum)");
    for (double[] s : settings) {
      double[] p = joint("AB", s[0], s[1], s[2], n, rng);
      System.out.printf("  %6.2f %6.2f %6.2f %7.4f %7.4f %7.4f %7.4f %7.4f %7.4f %7.4f %7.4f%n", s[0], s[1], s[2],
          expect(p, 4), expect(p, 2), expect(p, 1), expect(p, 6), expect(p, 5), expect(p, 3), expect(p, 7),
          Math.cos(s[0] + s[1] + s[2]));
    }
    System.out.println("  no far setting moves a list: <z> and <xz> as phiB turns (phiA = 0.4, phiC = -0.2)");
    for (double pb = 0; pb < Math.PI; pb += Math.PI / 6) {
      double[] p = joint("AB", 0.4, pb, -0.2, n, rng);
      System.out.printf("    phiB = %5.2f   <z> = %7.4f   <xz> = %7.4f   P(z = +1) = %.4f%n", pb, expect(p, 1),
          expect(p, 5), (1 + expect(p, 1)) / 2);
    }
    System.out.println();

    System.out.println("Part 3: Mermin's settings, XXX and XYY, YXY, YYX (X = 0, Y = pi/2), 100000 triples each");
    double[][] mermin = {{0, 0, 0}, {0, h, h}, {h, 0, h}, {h, h, 0}};
    int[] want = {1, -1, -1, -1};
    for (String scheme : new String[] {"AB", "BC", "AC", "local"}) {
      int miss = 0;
      double mm = 0;
      for (int k = 0; k < 4; k++) {
        double e = 0;
        for (int i = 0; i < 100_000; i++) {
          Cx[] r = records(mermin[k][0], mermin[k][1], mermin[k][2], 2 * Math.PI * rng.nextDouble(),
              2 * Math.PI * rng.nextDouble());
          int[] c = clicks(scheme, r[0], r[1], r[2]);
          int prod = c[0] * c[1] * c[2];
          if (prod != want[k]) miss++;
          e += prod / 1e5;
        }
        mm += want[k] * e;
      }
      System.out.printf("  %-5s  products off Mermin's value: %6d of 400000   M = <XXX> - <XYY> - <YXY> - <YYX> = %.4f%n",
          scheme.equals("local") ? "local" : scheme, miss, mm);
    }
    System.out.println("  (local: each click the sign of its own record, no meeting; any local model has |M| <= 2)");
    System.out.println();

    System.out.println("Part 4: the gauge, flipping two of the three photons (their product stays 1), 100000 draws");
    String[] flipName = {"A and B", "A and C", "B and C"};
    double[][] shift = {{Math.PI, Math.PI}, {Math.PI, 0}, {0, Math.PI}};
    for (int g = 0; g < 3; g++) {
      int factKept = 0, prodKept = 0, zRule = 0;
      for (int i = 0; i < 100_000; i++) {
        double pa = rng.nextDouble() * 7, pb = rng.nextDouble() * 7, pc = rng.nextDouble() * 7;
        double t1 = 2 * Math.PI * rng.nextDouble(), t2 = 2 * Math.PI * rng.nextDouble();
        Cx[] r = records(pa, pb, pc, t1, t2), s = records(pa, pb, pc, t1 + shift[g][0], t2 + shift[g][1]);
        if (fact(r[0], r[1], r[2]) == fact(s[0], s[1], s[2])) factKept++;
        int[] c = clicks("AB", r[0], r[1], r[2]), d = clicks("AB", s[0], s[1], s[2]);
        if (c[0] * c[1] * c[2] == d[0] * d[1] * d[2]) prodKept++;
        int zSign = g == 0 ? 1 : -1; // C is flipped by A-and-C and by B-and-C, kept by A-and-B
        if (d[2] == zSign * c[2]) zRule++;
      }
      System.out.printf("  flip %s: joint fact kept %d, product xyz kept %d, set click z follows C %d (of 100000)%n",
          flipName[g], factKept, prodKept, zRule);
    }
  }
}
