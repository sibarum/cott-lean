import java.util.*;

/**
 * Measurements with more than two outcomes in the rotor meeting, either end local, and deterministic meetings
 * (CliffordMachine/docs/rotors-and-bell.md, "Measurements with more outcomes, as readings").
 *
 * Algebra as in RotorBellBench: Cl(2,0) on the Poincare circle, a polarizer at phi is the unit vector at 2 phi, the
 * source emits a uniform unit vector p, Alice's record against a direction a is a p, Bob's is p b, and the meeting
 * multiplies records, so the relation (a p)(p b) = a b is formed without a, b or p in view.
 *
 * Alice measures with outcomes k: directions a_k on the circle and weights t_k, balanced (sum t_k = 1,
 * sum t_k a_k = 0). Bob has a polarizer b with outcomes y = +-1.
 *
 * The reading. A local end reads its own records by Malus's law against each direction, weighted: outcome k with
 * probability t_k (1 + <a_k p>_0). For Bob, two outcomes b, -b with weights 1/2. A set end reads the direction the
 * local end's result steers it to with the same kind of rule, through a rule f of the relation: the probability of
 * outcome k is 2 t_k f(relation of a_k to the steered direction); for two outcomes this is f itself.
 *
 * Model A: Alice local, Bob set at the meeting: Bob "+" with probability f((a_k p)(p b)).
 * Model B: Bob local, Alice set at the meeting: outcome k with probability 2 t_k f(y (a_k p)(p b)).
 *
 * If A and B are to give the same joint distribution, Bob's list in A must be the 1/2 his own record gives. Lean
 * (born_of_local_list) says that can hold for every balanced measurement only with the rotor rule
 * f(M) = <R>_0^2, R = (1 + M)/|1 + M|. This bench
 * runs both models with that rule and with the rule linear in the angle, f(M) = 1 - |arg M| / pi (the textbook local
 * model's), and compares each with quantum mechanics, computed from 4x4 matrices: effects t_k (1 + a_k . sigma) at
 * Alice, projectors (1 + y b . sigma)/2 at Bob, on Phi+ = (|HH> + |VV>)/sqrt 2.
 *
 * Checks, per measurement and Bob setting: the largest cell error of A and of B against quantum mechanics and against
 * each other; Bob's list in A (should be 1/2 whatever Alice measures) and Alice's list in B (should be t_k). For the
 * linear rule also: how far the set end's probabilities in B are from adding to 1 (they are renormalized to sample).
 *
 * Part 3 runs three deterministic meetings, nothing drawn but the source: T reads the three-outcome result at its own end
 * and sets Bob at the meeting, S reads Bob by the sign of his record and sets the three-outcome result at the meeting. All are checked
 * against quantum mechanics and under the gauge p -> -p, and against each other pair by pair.
 * U reads Bob by his record's gauge-invariant angle and sets the three-outcome result at the meeting; T and U are gauge
 * invariant, S is not, because it reads Bob by the gauge-odd sign. Part 4 checks one end alone: does a reading of one
 * photon add to 1 for every photon? Part 5 builds a reading from the algebra that sees the rest of the list (through
 * Q = sum t_l a_l^2): total, nonnegative (lam <= (1 - |Q|)/16 is enough), consistent when an outcome is split, and the
 * rotor rule on every polarizer, yet the same outcome reads differently on two lists; a coin choosing between devices,
 * read as the device of the mixed list, catches it (Lean: noncontextual, born_of_mixing).
 *
 * Run: java tools/MultiOutcomeBench.java [samples per setting, default 400000]
 */
public class MultiOutcomeBench {

  /** An even multivector of Cl(2,0): s + B e12. */
  record Rotor(double s, double b) {
    Rotor mul(Rotor o) { return new Rotor(s * o.s - b * o.b, s * o.b + b * o.s); }
    Rotor scale(double c) { return new Rotor(c * s, c * b); }
    double norm() { return Math.sqrt(s * s + b * b); }
  }

  /** A vector of Cl(2,0): x e1 + y e2. */
  record Vec(double x, double y) {
    Rotor mul(Vec o) { return new Rotor(x * o.x + y * o.y, x * o.y - y * o.x); }
    static Vec poincare(double deg) { double t = Math.toRadians(deg); return new Vec(Math.cos(t), Math.sin(t)); }
    static Vec polarizer(double deg) { return poincare(2 * deg); }
  }

  /** A measurement: directions on the Poincare circle and weights. */
  record Measurement(String name, Vec[] a, double[] t) {
    int n() { return a.length; }
    double[] balance() {
      double st = 0, sx = 0, sy = 0;
      for (int k = 0; k < n(); k++) { st += t[k]; sx += t[k] * a[k].x(); sy += t[k] * a[k].y(); }
      return new double[]{st, sx, sy};
    }
  }

  interface Rule { double same(Rotor m); }

  /** The rotor rule: <R>_0^2 with R = (1 + M) / |1 + M|. */
  static final Rule ROTOR = m -> {
    Rotor onePlus = new Rotor(1 + m.s(), m.b());
    double n = onePlus.norm();
    if (n < 1e-12) return 0;
    double r0 = onePlus.s() / n;
    return r0 * r0;
  };

  /** The rule linear in the angle of the relation. */
  static final Rule LINEAR = m -> 1 - Math.abs(Math.atan2(m.b(), m.s())) / Math.PI;

  static int draw(double[] w, Random rng) {
    double u = rng.nextDouble(), c = 0;
    for (int k = 0; k < w.length; k++) { c += w[k]; if (u < c) return k; }
    return w.length - 1;
  }

  /** Result of one run: joint frequencies [k][y], y index 0 for +, 1 for -, and the largest |sum - 1| at a set end. */
  record Run(double[][] joint, double normDefect) {}

  static Run run(char model, Measurement m, Vec b, Rule f, int samples, Random rng) {
    int n = m.n();
    long[][] count = new long[n][2];
    double defect = 0;
    double[] w = new double[n];
    for (int s = 0; s < samples; s++) {
      double phi = 2 * Math.PI * rng.nextDouble();
      Vec p = new Vec(Math.cos(phi), Math.sin(phi));
      Rotor bobRec = p.mul(b);
      Rotor[] rel = new Rotor[n];
      for (int k = 0; k < n; k++) rel[k] = m.a()[k].mul(p).mul(bobRec);   // the meeting: (a_k p)(p b)
      int k, y;
      if (model == 'A') {
        for (int j = 0; j < n; j++) w[j] = m.t()[j] * (1 + m.a()[j].mul(p).s());
        k = draw(w, rng);
        y = rng.nextDouble() < f.same(rel[k]) ? 0 : 1;
      } else {
        y = rng.nextDouble() < (1 + bobRec.s()) / 2 ? 0 : 1;
        double sign = y == 0 ? 1 : -1, sum = 0;
        for (int j = 0; j < n; j++) { w[j] = 2 * m.t()[j] * f.same(rel[j].scale(sign)); sum += w[j]; }
        defect = Math.max(defect, Math.abs(sum - 1));
        for (int j = 0; j < n; j++) w[j] /= sum;
        k = draw(w, rng);
      }
      count[k][y]++;
    }
    double[][] joint = new double[n][2];
    for (int k = 0; k < n; k++) for (int y = 0; y < 2; y++) joint[k][y] = (double) count[k][y] / samples;
    return new Run(joint, defect);
  }

  // ---- quantum mechanics, from matrices ----

  static double[][] pauliCombo(double c0, double cz, double cx) {
    return new double[][]{{c0 + cz, cx}, {cx, c0 - cz}};
  }

  static double[][] kron(double[][] x, double[][] y) {
    double[][] r = new double[4][4];
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++)
      for (int k = 0; k < 2; k++) for (int l = 0; l < 2; l++) r[2 * i + k][2 * j + l] = x[i][j] * y[k][l];
    return r;
  }

  static double[][] quantum(Measurement m, Vec b) {
    double[] phi = {1 / Math.sqrt(2), 0, 0, 1 / Math.sqrt(2)};
    double[][] joint = new double[m.n()][2];
    for (int k = 0; k < m.n(); k++) for (int y = 0; y < 2; y++) {
      double t = m.t()[k], sy = y == 0 ? 1 : -1;
      double[][] e = pauliCombo(t, t * m.a()[k].x(), t * m.a()[k].y());
      double[][] pr = pauliCombo(0.5, 0.5 * sy * b.x(), 0.5 * sy * b.y());
      double[][] op = kron(e, pr);
      double v = 0;
      for (int r = 0; r < 4; r++) for (int c = 0; c < 4; c++) v += phi[r] * op[r][c] * phi[c];
      joint[k][y] = v;
    }
    return joint;
  }

  static double maxDiff(double[][] x, double[][] y) {
    double d = 0;
    for (int k = 0; k < x.length; k++) for (int j = 0; j < 2; j++) d = Math.max(d, Math.abs(x[k][j] - y[k][j]));
    return d;
  }

  static double bobPlus(double[][] j) { double s = 0; for (double[] r : j) s += r[0]; return s; }

  static double aliceDev(double[][] j, double[] t) {
    double d = 0;
    for (int k = 0; k < t.length; k++) d = Math.max(d, Math.abs(j[k][0] + j[k][1] - t[k]));
    return d;
  }

  // ---- the measurements ----

  static Measurement trine() {
    return new Measurement("trine (polarizers 0, 60, 120)",
        new Vec[]{Vec.polarizer(0), Vec.polarizer(60), Vec.polarizer(120)}, new double[]{1 / 3.0, 1 / 3.0, 1 / 3.0});
  }

  static Measurement twoOutcome() {
    return new Measurement("two outcomes (polarizer 10)",
        new Vec[]{Vec.polarizer(10), Vec.polarizer(100)}, new double[]{0.5, 0.5});
  }

  /** The family of the Lean proof: {M, conj M, -1} with weights 1/(2 + 2x), 1/(2 + 2x), x/(1 + x), x = <M>_0. */
  static Measurement family(double poincareDeg) {
    double x = Math.cos(Math.toRadians(poincareDeg));
    double w = 1 / (2 + 2 * x);
    return new Measurement("{M, conj M, -1}, M at " + poincareDeg + " deg",
        new Vec[]{Vec.poincare(poincareDeg), Vec.poincare(-poincareDeg), Vec.poincare(180)},
        new double[]{w, w, x / (1 + x)});
  }

  /** Three random directions whose triangle holds the centre, with the barycentric weights of the centre. */
  static Measurement randomTriangle(Random rng) {
    while (true) {
      Vec[] a = new Vec[3];
      for (int k = 0; k < 3; k++) a[k] = Vec.poincare(360 * rng.nextDouble());
      // weights proportional to the opposite sub-triangle areas, signed; all positive iff the centre is inside
      double w0 = a[1].x() * a[2].y() - a[2].x() * a[1].y();
      double w1 = a[2].x() * a[0].y() - a[0].x() * a[2].y();
      double w2 = a[0].x() * a[1].y() - a[1].x() * a[0].y();
      if ((w0 > 0 && w1 > 0 && w2 > 0) || (w0 < 0 && w1 < 0 && w2 < 0)) {
        double s = w0 + w1 + w2;
        return new Measurement("random triangle", a, new double[]{w0 / s, w1 / s, w2 / s});
      }
    }
  }

  // ---- deterministic meetings: nothing drawn but the source ----

  static double frac(double x) { return x - Math.floor(x); }

  static double arg(Rotor r) { return Math.atan2(r.b(), r.s()); }

  /**
   * Model T: Alice's outcome read from her own record alone, by its gauge-invariant angle: v = frac(arg(a_1 p) / pi),
   * unchanged by p -> -p. Outcome k is the k-th arc of [0, 1), of length t_k. The meeting number is the photon's phase
   * within that arc, u = (v - start_k) / t_k, and Bob is "+" iff u < f((a_k p)(p b)). Returns {k, y}.
   */
  static int[] modelT(Measurement m, Vec b, Vec p, Rule f) {
    double v = frac(arg(m.a()[0].mul(p)) / Math.PI), start = 0;
    int k = 0;
    while (k < m.n() - 1 && v >= start + m.t()[k]) { start += m.t()[k]; k++; }
    double u = (v - start) / m.t()[k];
    Rotor rel = m.a()[k].mul(p).mul(p.mul(b));
    return new int[]{k, u < f.same(rel) ? 0 : 1};
  }

  /**
   * Model S: Bob's click read from his own record alone, sign <p b>_2, as model E does for two outcomes; Alice's outcome
   * set at the meeting, k by the weights 2 t_k f(y (a_k p)(p b)) at the photon's phase as the two records hold it,
   * frac((arg(a_1 p) - arg(p b)) / 2 pi). Returns {k, y}.
   */
  static int[] modelS(Measurement m, Vec b, Vec p, Rule f) {
    Rotor bobRec = p.mul(b);
    int y = bobRec.b() >= 0 ? 0 : 1;
    double sign = y == 0 ? 1 : -1;
    double v = frac((arg(m.a()[0].mul(p)) - arg(bobRec)) / (2 * Math.PI)), c = 0;
    int k = m.n() - 1;
    for (int j = 0; j < m.n(); j++) {
      c += 2 * m.t()[j] * f.same(m.a()[j].mul(p).mul(bobRec).scale(sign));
      if (v < c) { k = j; break; }
    }
    return new int[]{k, y};
  }

  /**
   * Model U: Bob read at his own end by his record's gauge-invariant angle, v = frac(arg(p b) / pi), unchanged by
   * p -> -p: "+" on the first half of [0, 1). Alice's outcome is set at the meeting by the weights 2 t_k f(y (a_k p)(p b))
   * at the phase within Bob's half. Returns {k, y}; the weights' total is in DEFECT[0] (largest |total - 1| so far).
   */
  static final double[] DEFECT = {0};

  static int[] modelU(Measurement m, Vec b, Vec p, Rule f) {
    Rotor bobRec = p.mul(b);
    double v = frac(arg(bobRec) / Math.PI);
    int y = v < 0.5 ? 0 : 1;
    double u = y == 0 ? v / 0.5 : (v - 0.5) / 0.5, sign = y == 0 ? 1 : -1, total = 0;
    double[] w = new double[m.n()];
    for (int j = 0; j < m.n(); j++) { w[j] = 2 * m.t()[j] * f.same(m.a()[j].mul(p).mul(bobRec).scale(sign)); total += w[j]; }
    DEFECT[0] = Math.max(DEFECT[0], Math.abs(total - 1));
    double c = 0;
    int k = m.n() - 1;
    for (int j = 0; j < m.n(); j++) { c += w[j] / total; if (u < c) { k = j; break; } }
    return new int[]{k, y};
  }

  interface Det { int[] at(Measurement m, Vec b, Vec p, Rule f); }

  /** Joint distribution of a deterministic model over the source, and the fraction of photons whose pair changes under p -> -p. */
  static double[] detRun(Det model, Measurement m, Vec b, int samples, Random rng, double[][] joint) {
    long changed = 0;
    for (int s = 0; s < samples; s++) {
      double phi = 2 * Math.PI * rng.nextDouble();
      Vec p = new Vec(Math.cos(phi), Math.sin(phi));
      int[] r = model.at(m, b, p, ROTOR), q = model.at(m, b, new Vec(-p.x(), -p.y()), ROTOR);
      joint[r[0]][r[1]] += 1.0 / samples;
      if (r[0] != q[0] || r[1] != q[1]) changed++;
    }
    return new double[]{(double) changed / samples};
  }

  static double detAgree(Det x, Det z, Measurement m, Vec b, int samples, Random rng) {
    long same = 0;
    for (int s = 0; s < samples; s++) {
      double phi = 2 * Math.PI * rng.nextDouble();
      Vec p = new Vec(Math.cos(phi), Math.sin(phi));
      int[] r = x.at(m, b, p, ROTOR), q = z.at(m, b, p, ROTOR);
      if (r[0] == q[0] && r[1] == q[1]) same++;
    }
    return (double) same / samples;
  }

  public static void main(String[] args) {
    int samples = args.length > 0 ? Integer.parseInt(args[0]) : 400000;
    Random rng = new Random(20261220L);
    List<Measurement> ms = List.of(twoOutcome(), trine(), family(70), randomTriangle(new Random(7)));
    double[] bobDeg = {0, 22.5, 45, 80};

    System.out.println("Multi-outcome meeting, " + samples + " samples per setting");
    for (Measurement m : ms) {
      double[] bal = m.balance();
      System.out.printf("  %-36s weights %s, balance: sum t - 1 = %.1e, |sum t a| = %.1e%n", m.name(),
          Arrays.toString(Arrays.stream(m.t()).map(v -> Math.round(v * 1e4) / 1e4).toArray()),
          bal[0] - 1, Math.hypot(bal[1], bal[2]));
    }

    for (Rule f : List.of(ROTOR, LINEAR)) {
      System.out.println();
      System.out.println(f == ROTOR ? "Part 1: the rotor rule" : "Part 2: the rule linear in the angle");
      System.out.println("  measurement                          Bob   A-QM    B-QM    A-B     Bob+ in A  Alice dev in B"
          + (f == LINEAR ? "  B sum defect" : ""));
      for (Measurement m : ms) {
        for (double bd : bobDeg) {
          Vec b = Vec.polarizer(bd);
          double[][] q = quantum(m, b);
          Run ra = run('A', m, b, f, samples, rng), rb = run('B', m, b, f, samples, rng);
          System.out.printf("  %-36s %5.1f  %.4f  %.4f  %.4f  %.4f     %.4f", m.name(), bd,
              maxDiff(ra.joint(), q), maxDiff(rb.joint(), q), maxDiff(ra.joint(), rb.joint()),
              bobPlus(ra.joint()), aliceDev(rb.joint(), m.t()));
          if (f == LINEAR) System.out.printf("          %.4f", rb.normDefect());
          System.out.println();
        }
      }
    }

    System.out.println();
    System.out.println("Part 3: deterministic meetings with the rotor rule, nothing drawn but the source");
    System.out.println("  T: Alice's outcome from her own record, Bob set at the meeting");
    System.out.println("  S: Bob's click from the sign of his own record, Alice's outcome set at the meeting");
    System.out.println("  U: Bob's click from his own record's gauge-invariant angle, Alice's outcome set at the meeting");
    System.out.println("  measurement                          Bob   T-QM    S-QM    U-QM    changed by p->-p: T     S       U       T = S   T = U");
    for (Measurement m : ms.subList(1, ms.size())) {
      for (double bd : bobDeg) {
        Vec b = Vec.polarizer(bd);
        double[][] q = quantum(m, b);
        double[][] jt = new double[m.n()][2], js = new double[m.n()][2], ju = new double[m.n()][2];
        double ct = detRun(MultiOutcomeBench::modelT, m, b, samples, rng, jt)[0];
        double cs = detRun(MultiOutcomeBench::modelS, m, b, samples, rng, js)[0];
        double cu = detRun(MultiOutcomeBench::modelU, m, b, samples, rng, ju)[0];
        System.out.printf("  %-36s %5.1f  %.4f  %.4f  %.4f                    %.4f  %.4f  %.4f  %.4f  %.4f%n", m.name(), bd,
            maxDiff(jt, q), maxDiff(js, q), maxDiff(ju, q), ct, cs, cu,
            detAgree(MultiOutcomeBench::modelT, MultiOutcomeBench::modelS, m, b, samples, rng),
            detAgree(MultiOutcomeBench::modelT, MultiOutcomeBench::modelU, m, b, samples, rng));
      }
    }
    System.out.printf("  U's set-end weights, largest |total - 1| with the rotor rule: %.1e%n", DEFECT[0]);
    DEFECT[0] = 0;
    for (Measurement m : ms.subList(1, ms.size()))
      for (double bd : bobDeg) {
        Vec b = Vec.polarizer(bd);
        for (int s = 0; s < 20000; s++) {
          double phi = 2 * Math.PI * rng.nextDouble();
          modelU(m, b, new Vec(Math.cos(phi), Math.sin(phi)), LINEAR);
        }
      }
    System.out.printf("  U's set-end weights, largest |total - 1| with the linear rule: %.4f%n", DEFECT[0]);

    System.out.println();
    System.out.println("Part 4: one end alone. A local reading 2 t_k g(a_k p) of one photon, largest |total - 1| over photons");
    for (Rule g : List.of(ROTOR, LINEAR)) {
      double worst = 0;
      for (Measurement m : ms)
        for (int s = 0; s < 20000; s++) {
          double phi = 2 * Math.PI * rng.nextDouble();
          Vec p = new Vec(Math.cos(phi), Math.sin(phi));
          double total = 0;
          for (int k = 0; k < m.n(); k++) total += 2 * m.t()[k] * g.same(m.a()[k].mul(p));
          worst = Math.max(worst, Math.abs(total - 1));
        }
      System.out.printf("  %-8s %.4f%n", g == ROTOR ? "rotor" : "linear", worst);
    }

    System.out.println();
    System.out.println("Part 5: a contextual reading built from the algebra, and the coin that rules it out");
    System.out.println("  R_k = t_k (1 + a_k.p) + lam t_k Re((a_k^2 - Q) conj(p)^2), Q = sum t_l a_l^2, lam = (1 - |Q|^2)/32");
    List<Measurement> pool = new ArrayList<>(ms);
    for (int s = 0; s < 2000; s++) pool.add(randomTriangle(rng));
    for (int s = 0; s < 500; s++) pool.add(mix(0.5, randomTriangle(rng), randomTriangle(rng)));
    double tot = 0, low = Double.MAX_VALUE, pol = 0;
    for (Measurement m : pool)
      for (int s = 0; s < 400; s++) {
        double phi = 2 * Math.PI * rng.nextDouble();
        Vec p = new Vec(Math.cos(phi), Math.sin(phi));
        double[] r = contextual(m, p);
        double sum = 0;
        for (double v : r) { sum += v; low = Math.min(low, v); }
        tot = Math.max(tot, Math.abs(sum - 1));
        if (m.n() == 2) pol = Math.max(pol, Math.abs(r[0] - 2 * m.t()[0] * ROTOR.same(m.a()[0].mul(p))));
      }
    System.out.printf("  largest |total - 1|: %.1e   smallest probability: %.2e   largest change from the rotor rule on a polarizer: %.1e%n",
        tot, low, pol);
    Measurement tr = trine(), pz = new Measurement("polarizer 0", new Vec[]{Vec.polarizer(0), Vec.polarizer(90)},
        new double[]{0.5, 0.5});
    Measurement split = new Measurement("trine, outcome 0 split",
        new Vec[]{tr.a()[0], tr.a()[0], tr.a()[1], tr.a()[2]}, new double[]{1 / 6.0, 1 / 6.0, 1 / 3.0, 1 / 3.0});
    Measurement coinTP = mix(0.5, tr, pz), coinPP = mix(0.5, pz, pz);
    double merge = 0, coin = 0, ctx = 0, base = 0;
    for (int s = 0; s < 20000; s++) {
      double phi = 2 * Math.PI * rng.nextDouble();
      Vec p = new Vec(Math.cos(phi), Math.sin(phi));
      double[] rt = contextual(tr, p), rs = contextual(split, p), rp = contextual(pz, p);
      double[] rTP = contextual(coinTP, p), rPP = contextual(coinPP, p);
      merge = Math.max(merge, Math.abs(rs[0] + rs[1] - rt[0]));
      for (int k = 0; k < 3; k++) coin = Math.max(coin, Math.abs(rTP[k] - 0.5 * rt[k]));
      for (int k = 0; k < 2; k++) coin = Math.max(coin, Math.abs(rTP[3 + k] - 0.5 * rp[k]));
      // the same outcome, weight 1/4 along polarizer 0, on two lists
      ctx = Math.max(ctx, Math.abs(rTP[3] - rPP[0]));
      base = Math.max(base, Math.abs(rPP[0] - 0.5 * rp[0]));
    }
    System.out.printf("  splitting an outcome in two and adding back: %.1e (consistent)%n", merge);
    System.out.printf("  a coin choosing trine or polarizer, against the chosen device's reading halved: %.4f%n", coin);
    System.out.printf("  outcome (1/4, polarizer 0) read on {coin: trine | polarizer} and on {coin: polarizer | polarizer}: %.4f apart%n", ctx);
    System.out.printf("  (the coin between two polarizers keeps it: %.1e)%n", base);
  }

  /** Measurement m with weights times q beside m' with weights times 1 - q: the device a coin makes. */
  static Measurement mix(double q, Measurement m, Measurement m2) {
    int n = m.n(), k2 = m2.n();
    Vec[] a = new Vec[n + k2];
    double[] t = new double[n + k2];
    for (int k = 0; k < n; k++) { a[k] = m.a()[k]; t[k] = q * m.t()[k]; }
    for (int k = 0; k < k2; k++) { a[n + k] = m2.a()[k]; t[n + k] = (1 - q) * m2.t()[k]; }
    return new Measurement("coin", a, t);
  }

  /** A total reading that sees the rest of the list, through Q = sum t_l a_l^2 (complex squares on the circle). */
  static double[] contextual(Measurement m, Vec p) {
    double qx = 0, qy = 0;
    for (int k = 0; k < m.n(); k++) {
      Vec a = m.a()[k];
      qx += m.t()[k] * (a.x() * a.x() - a.y() * a.y());
      qy += m.t()[k] * (2 * a.x() * a.y());
    }
    double lam = (1 - (qx * qx + qy * qy)) / 32;
    double cx = p.x() * p.x() - p.y() * p.y(), cy = -2 * p.x() * p.y(); // conj(p)^2
    double[] r = new double[m.n()];
    for (int k = 0; k < m.n(); k++) {
      Vec a = m.a()[k];
      double dx = a.x() * a.x() - a.y() * a.y() - qx, dy = 2 * a.x() * a.y() - qy;
      double re = dx * cx - dy * cy;
      r[k] = m.t()[k] * (1 + a.x() * p.x() + a.y() * p.y()) + lam * m.t()[k] * re;
    }
    return r;
  }
}
