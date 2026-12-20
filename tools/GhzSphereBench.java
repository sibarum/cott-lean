import java.util.Random;

/**
 * GHZ with settings anywhere on the sphere, in the rotor picture of Bell correlations
 * (CliffordMachine/docs/rotors-and-bell.md, "GHZ with settings out of the plane").
 *
 * A setting is a Bloch direction n = (w, z), w = sin(theta) e^{i phi} its part in the plane and z = cos(theta) its part
 * along the axis, held as a rotor so that its phase phi survives at the poles. The source emits a random symmetry of
 * the relation: rotations about the axis by t1, t2, t3 with t1 + t2 + t3 = 0, and with probability 1/2 the half turn
 * about e1 applied to all three (lambda = -1). Each detector's record is its setting seen through its own photon:
 * phase t + lambda*phi, axis part lambda*z, so w' = e^{it} w (lambda = +1) or e^{it} conj(w) (lambda = -1).
 *
 * The meeting reads from the records only: the in-plane product Re(w1' w2' w3') = Re(w1 w2 w3), the photons dropping
 * out, and the axis products z_j' z_k' = z_j z_k.
 *
 * Two clicks are read locally, each from its own record alone: x = +1 iff frac(phase/2pi) < (1 + z')/2, Malus's law
 * against the record's own axis part, with the record's phase as the only number used; what is left of the phase
 * inside the chosen interval, rescaled to [0, 1), is the record's residual. The joint fact "xyz = +1" holds iff
 * u < (1 + (y z1 z3 + x z2 z3 + Re(w1 w2 w3))/(1 + x y z1 z2))/2, with u = frac(residual_A + residual_B), and the
 * third click is z = x y (fact ? +1 : -1). In the plane (all z = 0) this is the meeting of GhzMeetBench exactly.
 *
 * The target is quantum mechanics for (|000> + |111>)/sqrt 2, computed here from spinor amplitudes, not from the
 * formula P(x, y, z) = (1 + xy z1 z2 + xz z1 z3 + yz z2 z3 + xyz Re(w1 w2 w3))/8.
 *
 * Run: java tools/GhzSphereBench.java [triples per setting]
 */
public class GhzSphereBench {

  /** A setting on the Bloch sphere. */
  record Setting(double theta, double phi) {
    double z() { return Math.cos(theta); }
    double s() { return Math.sin(theta); }
    double wRe() { return s() * Math.cos(phi); }
    double wIm() { return s() * Math.sin(phi); }
  }

  /** A record: the setting seen through the photon. phase = t + lambda*phi, axis part lambda*z. */
  record Rec(double phase, double z, double s) {
    double wRe() { return s * Math.cos(phase); }
    double wIm() { return s * Math.sin(phase); }
  }

  static Rec record(Setting n, int lambda, double t) { return new Rec(t + lambda * n.phi, lambda * n.z(), n.s()); }

  /** Re(w1 w2 w3) for three records (or settings, through the same arithmetic). */
  static double triple(double ar, double ai, double br, double bi, double cr, double ci) {
    double pr = ar * br - ai * bi, pi = ar * bi + ai * br;
    return pr * cr - pi * ci;
  }

  static double frac(double v) { return v - Math.floor(v); }

  /** The local click and its residual, from one record alone. */
  static double[] local(Rec r) {
    double v = frac(r.phase / (2 * Math.PI)), p = (1 + r.z) / 2;
    if (v < p) return new double[] {1, p > 0 ? v / p : 0};
    return new double[] {-1, p < 1 ? (v - p) / (1 - p) : 0};
  }

  /** P(product +1 | the two local clicks), from the records: the meeting's rule. i, j local; k set. */
  static double factProb(Rec[] r, int i, int j, int k, int xi, int xj) {
    double R = triple(r[0].wRe(), r[0].wIm(), r[1].wRe(), r[1].wIm(), r[2].wRe(), r[2].wIm());
    double d = 1 + xi * xj * r[i].z * r[j].z;
    if (d <= 1e-15) return 0.5; // the pair (xi, xj) never happens
    double v = (1 + (xj * r[i].z * r[k].z + xi * r[j].z * r[k].z + R) / d) / 2;
    return Math.max(0, Math.min(1, v));
  }

  /** Three clicks with the pair (i, j) read locally and k set at the meeting. */
  static int[] clicks(Rec[] r, int i, int j) {
    int k = 3 - i - j;
    double[] li = local(r[i]), lj = local(r[j]);
    int xi = (int) li[0], xj = (int) lj[0];
    double u = frac(li[1] + lj[1]);
    int fact = u < factProb(r, i, j, k, xi, xj) ? 1 : -1;
    int[] c = new int[3];
    c[i] = xi;
    c[j] = xj;
    c[k] = xi * xj * fact;
    return c;
  }

  static Rec[] emit(Setting[] n, Random rng) {
    int lambda = rng.nextBoolean() ? 1 : -1;
    double t1 = 2 * Math.PI * rng.nextDouble(), t2 = 2 * Math.PI * rng.nextDouble();
    return new Rec[] {record(n[0], lambda, t1), record(n[1], lambda, t2), record(n[2], lambda, -t1 - t2)};
  }

  /** Quantum P(x, y, z) for (|000> + |111>)/sqrt 2, from the eigen-spinors of n.sigma. */
  static double quantum(Setting[] n, int[] x) {
    double ar = 1, ai = 0, br = 1, bi = 0; // products of conj(<0|psi_k>) and conj(<1|psi_k>)
    for (int k = 0; k < 3; k++) {
      double c = Math.cos(n[k].theta / 2), s = Math.sin(n[k].theta / 2), ph = n[k].phi;
      // |+n> = (c, e^{i ph} s), |-n> = (s, -e^{i ph} c)
      double a0r, a0i, a1r, a1i;
      if (x[k] > 0) { a0r = c; a0i = 0; a1r = s * Math.cos(ph); a1i = s * Math.sin(ph); }
      else { a0r = s; a0i = 0; a1r = -c * Math.cos(ph); a1i = -c * Math.sin(ph); }
      a0i = -a0i; a1i = -a1i; // conjugate
      double nr = ar * a0r - ai * a0i, ni = ar * a0i + ai * a0r; ar = nr; ai = ni;
      nr = br * a1r - bi * a1i; ni = br * a1i + bi * a1r; br = nr; bi = ni;
    }
    double re = (ar + br) / Math.sqrt(2), im = (ai + bi) / Math.sqrt(2);
    return re * re + im * im;
  }

  static int idx(int[] c) { return (c[0] > 0 ? 4 : 0) + (c[1] > 0 ? 2 : 0) + (c[2] > 0 ? 1 : 0); }
  static int[] outcome(int i) { return new int[] {(i & 4) != 0 ? 1 : -1, (i & 2) != 0 ? 1 : -1, (i & 1) != 0 ? 1 : -1}; }

  static double[] joint(Setting[] n, int i, int j, int count, Random rng) {
    double[] p = new double[8];
    for (int m = 0; m < count; m++) p[idx(clicks(emit(n, rng), i, j))] += 1.0 / count;
    return p;
  }

  static double moment(double[] p, int a, int b, int c) {
    double s = 0;
    for (int i = 0; i < 8; i++) {
      int[] o = outcome(i);
      s += (a > 0 ? o[0] : 1) * (b > 0 ? o[1] : 1) * (c > 0 ? o[2] : 1) * p[i];
    }
    return s;
  }

  public static void main(String[] args) {
    Random rng = new Random(20261220L);
    int count = args.length > 0 ? Integer.parseInt(args[0]) : 400_000;
    double h = Math.PI / 2;

    System.out.println("Part 0: the meeting reads the settings' relation from the records, the photons dropping out");
    double e3 = 0, e2 = 0, qsum = 0;
    for (int m = 0; m < 100_000; m++) {
      Setting[] n = {new Setting(Math.PI * rng.nextDouble(), 7 * rng.nextDouble()),
          new Setting(Math.PI * rng.nextDouble(), 7 * rng.nextDouble()),
          new Setting(Math.PI * rng.nextDouble(), 7 * rng.nextDouble())};
      Rec[] r = emit(n, rng);
      double Rr = triple(r[0].wRe(), r[0].wIm(), r[1].wRe(), r[1].wIm(), r[2].wRe(), r[2].wIm());
      double Rs = triple(n[0].wRe(), n[0].wIm(), n[1].wRe(), n[1].wIm(), n[2].wRe(), n[2].wIm());
      e3 = Math.max(e3, Math.abs(Rr - Rs));
      e2 = Math.max(e2, Math.abs(r[0].z * r[1].z - n[0].z() * n[1].z()));
      double tot = 0;
      for (int i = 0; i < 8; i++) {
        int[] o = outcome(i);
        double f = (1 + o[0] * o[1] * n[0].z() * n[1].z() + o[0] * o[2] * n[0].z() * n[2].z()
            + o[1] * o[2] * n[1].z() * n[2].z() + o[0] * o[1] * o[2] * Rs) / 8;
        qsum = Math.max(qsum, Math.abs(f - quantum(n, o)));
        tot += quantum(n, o);
      }
      qsum = Math.max(qsum, Math.abs(tot - 1));
    }
    System.out.printf("  |Re(w1'w2'w3') - Re(w1 w2 w3)| <= %.1e, |z1'z2' - z1 z2| <= %.1e over 100000 draws%n", e3, e2);
    System.out.printf("  the closed form against the spinor amplitudes: <= %.1e%n%n", qsum);

    Setting[][] settings = {
        {new Setting(h, 0), new Setting(h, 0.7), new Setting(h, -1.9)},          // all in the plane
        {new Setting(0, 0), new Setting(0, 0), new Setting(0, 0)},               // all on the axis
        {new Setting(0, 0), new Setting(0, 0), new Setting(h, 0.4)},             // Z Z X
        {new Setting(0.7, 0.2), new Setting(1.9, -0.8), new Setting(1.2, 2.5)},
        {new Setting(0.3, 1.0), new Setting(0.4, 2.0), new Setting(2.8, -0.5)},
        {new Setting(Math.PI, 0), new Setting(1.0, 1.0), new Setting(2.0, 0.3)},
        {new Setting(1.4, 0.9), new Setting(0.9, 0.1), new Setting(1.6, -2.2)},
        {new Setting(2.2, -1.2), new Setting(0.15, 0.5), new Setting(0.6, 3.0)}};
    System.out.printf("Part 1: the joint distribution against quantum mechanics, %d triples per setting%n", count);
    System.out.printf("  (one standard error is %.4f at p = 1/8 and %.4f at p = 1/2, the largest cell here)%n",
        Math.sqrt(7.0 / 64 / count), Math.sqrt(0.25 / count));
    int[][] pairs = {{0, 1}, {1, 2}, {0, 2}};
    String[] names = {"AB", "BC", "AC"};
    for (int q = 0; q < 3; q++) {
      double dev = 0;
      for (Setting[] n : settings) {
        double[] p = joint(n, pairs[q][0], pairs[q][1], count, rng);
        for (int i = 0; i < 8; i++) dev = Math.max(dev, Math.abs(p[i] - quantum(n, outcome(i))));
      }
      System.out.printf("  pair %s read locally, the third set at the meeting: max |P - P_quantum| = %.4f%n", names[q], dev);
    }
    System.out.println();

    System.out.println("Part 2: moments (pair AB local): singles zero, pairs z_j z_k, the triple Re(w1 w2 w3)");
    System.out.println("     <x>     <y>     <z>    <xy>  z1z2    <xz>  z1z3    <yz>  z2z3   <xyz>  Re(w1w2w3)");
    for (Setting[] n : settings) {
      double[] p = joint(n, 0, 1, count, rng);
      double R = triple(n[0].wRe(), n[0].wIm(), n[1].wRe(), n[1].wIm(), n[2].wRe(), n[2].wIm());
      System.out.printf("  %7.4f %7.4f %7.4f %7.4f %5.2f %7.4f %5.2f %7.4f %5.2f %7.4f %7.4f%n", moment(p, 1, 0, 0),
          moment(p, 0, 1, 0), moment(p, 0, 0, 1), moment(p, 1, 1, 0), n[0].z() * n[1].z(), moment(p, 1, 0, 1),
          n[0].z() * n[2].z(), moment(p, 0, 1, 1), n[1].z() * n[2].z(), moment(p, 1, 1, 1), R);
    }
    System.out.println("  no far setting moves a list: C's set click and its pairing with A as B's setting crosses the sphere");
    for (double th = 0; th <= Math.PI + 1e-9; th += Math.PI / 4) {
      Setting[] n = {new Setting(0.8, 0.3), new Setting(th, 1.1), new Setting(1.3, -0.6)};
      double[] p = joint(n, 0, 1, count, rng);
      System.out.printf("    thetaB = %4.2f   <z> = %7.4f   <xz> = %7.4f (want %7.4f)%n", th, moment(p, 0, 0, 1),
          moment(p, 1, 0, 1), n[0].z() * n[2].z());
    }
    System.out.println();

    System.out.println("Part 3: certain outcomes, 100000 triples each, pair AB local");
    Setting X = new Setting(h, 0), Y = new Setting(h, h), Z = new Setting(0, 0);
    Object[][] certain = {{"XXX: xyz = +1", new Setting[] {X, X, X}, 7, 1}, {"XYY: xyz = -1", new Setting[] {X, Y, Y}, 7, -1},
        {"YXY: xyz = -1", new Setting[] {Y, X, Y}, 7, -1}, {"YYX: xyz = -1", new Setting[] {Y, Y, X}, 7, -1},
        {"ZZZ: x = y", new Setting[] {Z, Z, Z}, 6, 1}, {"ZZZ: x = z", new Setting[] {Z, Z, Z}, 5, 1},
        {"ZZX: x = y", new Setting[] {Z, Z, X}, 6, 1}, {"XZZ: y = z", new Setting[] {X, Z, Z}, 3, 1}};
    for (Object[] c : certain) {
      Setting[] n = (Setting[]) c[1];
      int mask = (int) c[2], want = (int) c[3], miss = 0;
      for (int m = 0; m < 100_000; m++) {
        int[] k = clicks(emit(n, rng), 0, 1);
        int v = ((mask & 4) != 0 ? k[0] : 1) * ((mask & 2) != 0 ? k[1] : 1) * ((mask & 1) != 0 ? k[2] : 1);
        if (v != want) miss++;
      }
      System.out.printf("  %-15s off in %d of 100000%n", c[0], miss);
    }
    System.out.println();

    System.out.println("Part 4: in the plane, with lambda = +1, the meeting of GhzMeetBench exactly (100000 draws)");
    int same = 0;
    for (int m = 0; m < 100_000; m++) {
      Setting[] n = {new Setting(h, 7 * rng.nextDouble()), new Setting(h, 7 * rng.nextDouble()),
          new Setting(h, 7 * rng.nextDouble())};
      double t1 = 2 * Math.PI * rng.nextDouble(), t2 = 2 * Math.PI * rng.nextDouble();
      Rec[] r = {record(n[0], 1, t1), record(n[1], 1, t2), record(n[2], 1, -t1 - t2)};
      int[] k = clicks(r, 0, 1);
      // GhzMeetBench: x = sign Im A, y = sign Im B, u from doubled phases, fact iff u < (1 + Re(ABC))/2
      double ap = n[0].phi + t1, bp = n[1].phi + t2, cp = n[2].phi - t1 - t2;
      int x = Math.sin(ap) > 0 ? 1 : -1, y = Math.sin(bp) > 0 ? 1 : -1;
      double u = frac((Math.atan2(Math.sin(2 * ap), Math.cos(2 * ap)) + Math.atan2(Math.sin(2 * bp), Math.cos(2 * bp)))
          / (2 * Math.PI));
      int fact = u < (1 + Math.cos(ap + bp + cp)) / 2 ? 1 : -1;
      if (k[0] == x && k[1] == y && k[2] == x * y * fact) same++;
    }
    System.out.printf("  all three clicks the same in %d of 100000%n", same);
  }
}
