import java.util.*;

/**
 * Bell correlations as one rotor whose middle drops out (CliffordMachine/docs/rotors-and-bell.md).
 *
 * Algebra: Cl(2,0) on the polarization plane. A polarizer at angle phi is the unit vector at 2 phi (the Poincare
 * circle, where polarizers 90 degrees apart are opposite). The source emits p, a unit vector. Alice's record is the
 * rotor a p, Bob's is p b. Comparing the records multiplies them: (a p)(p b) = a (p p) b = a b, since p p = 1.
 *
 * Who sees what. A Detector holds only its own setting and the photon it meets, and returns a record. The comparison
 * holds only the two records: it never sees a, b or p. Settings are turned into vectors with cos and sin of the
 * setting angle; no correlation formula is typed in anywhere.
 *
 * Model R (relational): the comparison forms the rotor R = (1 + M) / |1 + M| from M = (a p)(p b) and draws "same"
 *   with probability <R>_0^2. A single side's sign is a convention: p and -p are the same emission and flip both
 *   records. Each pair draws that convention as a coin sigma; Alice's bit is sigma, and Bob's bit, read against
 *   Alice's, is sigma times the joint fact. Bob's bit exists only once the records are compared: this is the third
 *   Bell assumption, a result held by each detector alone, dropped.
 * Model L (local sign): each detector writes its bit alone, sign(<a p>_0), and only the bits are compared.
 * Model M (local Malus): each detector passes its photon alone with probability (1 + <a p>_0) / 2, Malus's law.
 *
 * Checks: the gauge (p -> -p leaves the compared rotor unchanged), the correlation against angle, each list's mean
 * and its independence of the far setting, and CHSH at 0, 45 / 22.5, 67.5 degrees.
 *
 * Run: java tools/RotorBellBench.java [pairs per angle, default 400000]
 */
public class RotorBellBench {

  /** An even multivector of Cl(2,0): s + B e12. */
  record Rotor(double s, double b) {
    Rotor mul(Rotor o) { return new Rotor(s * o.s - b * o.b, s * o.b + b * o.s); }
    double norm() { return Math.sqrt(s * s + b * b); }
  }

  /** A vector of Cl(2,0): x e1 + y e2. */
  record Vec(double x, double y) {
    /** The geometric product u v = u . v + (u ^ v) e12. */
    Rotor mul(Vec o) { return new Rotor(x * o.x + y * o.y, x * o.y - y * o.x); }
    Vec neg() { return new Vec(-x, -y); }
    static Vec polarizer(double deg) { double t = Math.toRadians(2 * deg); return new Vec(Math.cos(t), Math.sin(t)); }
  }

  /** Knows its own setting only. */
  static final class Detector {
    private final Vec axis;
    private final boolean left;
    Detector(double deg, boolean left) { this.axis = Vec.polarizer(deg); this.left = left; }
    /** Alice reads a p, Bob reads p b. */
    Rotor record(Vec p) { return left ? axis.mul(p) : p.mul(axis); }
  }

  /** Knows the two records only. Probability that the results match. */
  static double compare(Rotor alice, Rotor bob) {
    Rotor m = alice.mul(bob);
    Rotor onePlus = new Rotor(1 + m.s(), m.b());
    double n = onePlus.norm();
    if (n < 1e-12) return 0;                 // M = -1: the settings are opposite, never the same
    double r0 = onePlus.s() / n;             // scalar part of the unit rotor (1 + M) / |1 + M|
    return r0 * r0;
  }

  static Vec randomPhoton(Random rng) {
    double t = 2 * Math.PI * rng.nextDouble();
    return new Vec(Math.cos(t), Math.sin(t));
  }

  /** Means of Alice's list, Bob's list and their product, for one model at settings (alpha, beta). */
  static double[] run(char model, double alpha, double beta, int pairs, Random rng) {
    Detector da = new Detector(alpha, true), db = new Detector(beta, false);
    long sa = 0, sb = 0, sab = 0;
    for (int i = 0; i < pairs; i++) {
      Vec p = randomPhoton(rng);
      Rotor ra = da.record(p), rb = db.record(p);
      int x, y;
      switch (model) {
        case 'R' -> {
          int sigma = rng.nextBoolean() ? 1 : -1;
          int joint = rng.nextDouble() < compare(ra, rb) ? 1 : -1;
          x = sigma; y = sigma * joint;
        }
        case 'L' -> { x = ra.s() >= 0 ? 1 : -1; y = rb.s() >= 0 ? 1 : -1; }
        default -> {
          x = rng.nextDouble() < (1 + ra.s()) / 2 ? 1 : -1;
          y = rng.nextDouble() < (1 + rb.s()) / 2 ? 1 : -1;
        }
      }
      sa += x; sb += y; sab += x * y;
    }
    return new double[]{(double) sa / pairs, (double) sb / pairs, (double) sab / pairs};
  }

  public static void main(String[] args) {
    int pairs = args.length > 0 ? Integer.parseInt(args[0]) : 400_000;
    Random rng = new Random(20261220L);

    System.out.println("Part 0: the middle drops out, and p -> -p changes nothing");
    double worstCancel = 0, worstGauge = 0;
    for (int i = 0; i < 100_000; i++) {
      double alpha = 180 * rng.nextDouble(), beta = 180 * rng.nextDouble();
      Detector da = new Detector(alpha, true), db = new Detector(beta, false);
      Vec p = randomPhoton(rng);
      Rotor m = da.record(p).mul(db.record(p));
      Rotor ab = Vec.polarizer(alpha).mul(Vec.polarizer(beta));
      worstCancel = Math.max(worstCancel, Math.hypot(m.s() - ab.s(), m.b() - ab.b()));
      Rotor mNeg = da.record(p.neg()).mul(db.record(p.neg()));
      worstGauge = Math.max(worstGauge, Math.hypot(m.s() - mNeg.s(), m.b() - mNeg.b()));
    }
    System.out.printf("  max |(a p)(p b) - a b| = %.1e,  max change under p -> -p = %.1e  (100000 draws)%n%n",
        worstCancel, worstGauge);

    System.out.printf("Part 1: correlation E against the angle between polarizers, %d pairs per angle%n", pairs);
    System.out.println("  delta    R: relational   L: local sign   M: local Malus   | Alice mean (R)  Bob mean (R)");
    for (int k = 0; k <= 12; k++) {
      double delta = 7.5 * k;
      double[] r = run('R', 0, delta, pairs, rng), l = run('L', 0, delta, pairs, rng), mm = run('M', 0, delta, pairs, rng);
      System.out.printf("  %5.1f    %+.4f          %+.4f          %+.4f           | %+.4f         %+.4f%n",
          delta, r[2], l[2], mm[2], r[0], r[1]);
    }
    double[] eq = run('M', 30, 30, pairs, rng);
    System.out.printf("  M at equal settings agrees %.4f of the time (R and L agree always)%n%n", (1 + eq[2]) / 2);

    System.out.println("Part 2: Alice's list does not depend on Bob's setting (model R, Alice at 0)");
    for (double beta : new double[]{0, 22.5, 45, 67.5, 90}) {
      double[] r = run('R', 0, beta, pairs, rng);
      System.out.printf("  Bob at %5.1f:  Alice mean %+.4f   Bob mean %+.4f%n", beta, r[0], r[1]);
    }
    System.out.println();

    System.out.println("Part 3: CHSH, a = 0, a' = 45, b = 22.5, b' = 67.5;  S = E(a,b) - E(a,b') + E(a',b) + E(a',b')");
    for (char model : new char[]{'R', 'L', 'M'}) {
      double s = run(model, 0, 22.5, pairs, rng)[2] - run(model, 0, 67.5, pairs, rng)[2]
          + run(model, 45, 22.5, pairs, rng)[2] + run(model, 45, 67.5, pairs, rng)[2];
      System.out.printf("  %c: S = %.4f%n", model, s);
    }
  }
}
