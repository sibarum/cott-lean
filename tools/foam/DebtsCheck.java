import java.util.*;
import sibarum.cott.ledger.*;

/**
 * Checks the floating-point settling in FoamDefect against the exact Debts.java, on small graphs: balls cut from both media with
 * a debt at the centre, and random graphs with random debts. Compares the flow on every link with Debts.settle, and the
 * heights (up to a constant) with Debts.split.
 */
public class DebtsCheck {
  static double worst = 0;
  static void check(String name, int n, int[] start, int[] other, Rational[] spare) {
    double[] s = new double[n];
    for (int i = 0; i < n; i++) s[i] = value(spare[i]);
    double[] h = FoamDefect.settle(n, start, other, s, new double[n]);
    Debts d = new Debts(n);
    List<int[]> ends = new ArrayList<>();
    // Every link is listed from both ends, so count it from one. Two nodes may be linked twice.
    for (int i = 0; i < n; i++) for (int e = start[i]; e < start[i + 1]; e++) if (i < other[e]) { d.link(i, other[e]); ends.add(new int[]{i, other[e]}); }
    Debts.Settled exact = d.settle(List.of(spare));
    if (!exact.left().stream().allMatch(q -> q.num().signum() == 0)) throw new AssertionError("something left over");
    List<Rational> up = d.split(exact.flow()).heights();
    double most = 0, mean = 0, off = 0, offH = 0;
    for (Rational q : up) mean += value(q) / n;
    for (int k = 0; k < ends.size(); k++) {
      double f = value(exact.flow().get(k));
      most = Math.max(most, Math.abs(f));
      off = Math.max(off, Math.abs(f - h[ends.get(k)[0]] + h[ends.get(k)[1]]));
    }
    for (int i = 0; i < n; i++) offH = Math.max(offH, Math.abs(value(up.get(i)) - mean - h[i]));
    System.out.printf("%s: %d nodes, %d links, largest flow %.4f, worst difference in a flow %.1e, in a height %.1e%n", name, n, ends.size(), most, off, offH);
    worst = Math.max(worst, Math.max(off, offH));
  }
  static double value(Rational r) { return new java.math.BigDecimal(r.num()).divide(new java.math.BigDecimal(r.den()), java.math.MathContext.DECIMAL64).doubleValue(); }

  static void ball(String name, FoamDefect.Medium m, double[] at, double R) {
    FoamDefect.Graph g = FoamDefect.debt(FoamDefect.cut(m, at, R));
    int n = g.spare().length, centre = 0;
    for (int i = 0; i < n; i++) if (g.spare()[i] < g.spare()[centre]) centre = i;
    int rim = 0;
    for (int i = 0; i < n; i++) if (g.spare()[i] > 0) rim++;
    Rational[] spare = new Rational[n];
    for (int i = 0; i < n; i++) spare[i] = i == centre ? Rational.of(-1) : g.spare()[i] > 0 ? new Rational(java.math.BigInteger.ONE, java.math.BigInteger.valueOf(rim)) : Rational.ZERO;
    check(name, n, g.start(), g.other(), spare);
  }

  public static void main(String[] a) {
    FoamDefect.Medium fcc = FoamDefect.fcc(6);
    ball("fcc ball, radius 1.5", fcc, new double[3], 1.5);
    ball("fcc ball, radius 2.3", fcc, new double[3], 2.3);
    FoamDefect.Medium glass = FoamDefect.glass(1000, 7);
    int c = FoamDefect.nearest(glass, new double[]{5, 5, 5});
    double[] at = Arrays.copyOfRange(glass.x(), 3 * c, 3 * c + 3);
    ball("glass ball, radius 1.7", glass, at, 1.7);
    ball("glass ball, radius 2.4", glass, at, 2.4);
    Random r = new Random(3);
    for (int t = 0; t < 20; t++) {
      int n = 5 + r.nextInt(25);
      List<List<Integer>> to = new ArrayList<>();
      for (int i = 0; i < n; i++) to.add(new ArrayList<>());
      for (int i = 1; i < 3 * n; i++) {
        int p = i < n ? i : r.nextInt(n), q = i < n ? r.nextInt(i) : r.nextInt(n);
        if (p != q) { to.get(p).add(q); to.get(q).add(p); }
      }
      int[] start = new int[n + 1];
      for (int i = 0; i < n; i++) start[i + 1] = start[i] + to.get(i).size();
      int[] other = to.stream().flatMap(List::stream).mapToInt(Integer::intValue).toArray();
      Rational[] spare = new Rational[n];
      int left = 0;
      for (int i = 1; i < n; i++) { int v = r.nextInt(11) - 5; left -= v; spare[i] = Rational.of(v); }
      spare[0] = Rational.of(left);
      check("random " + t, n, start, other, spare);
    }
    System.out.printf("worst difference anywhere: %.1e%n", worst);
    if (worst > 1e-10) throw new AssertionError("does not agree with Debts.java");
  }
}
