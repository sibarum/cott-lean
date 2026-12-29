import java.io.PrintWriter;
import java.nio.file.*;
import java.util.*;
import java.util.function.*;
import java.util.stream.IntStream;

/**
 * Does one defect in a 3D foam make the medium around it denser, and how does that fall off? See PROTOCOL.md for the
 * setup, the measures and what was predicted, and README.md for the answer.
 *
 * Model A: bubbles joined by springs, one defect, relaxed to lowest energy. Model B: a debt of 1 at one node, repaid evenly
 * at the boundary, settled by the rule of Debts.java (cott-ledger); DebtsCheck.java compares the two exactly.
 *
 * Run in parts, in any order, then report:
 *   java -Xmx3g tools/foam/FoamDefect.java tools/foam/results 40,60,80,100 0      (FCC)
 *   java -Xmx3g tools/foam/FoamDefect.java tools/foam/results 40,60,80,100 1      (glass, seed 1; and so on)
 *   java tools/foam/FoamDefect.java tools/foam/results report
 */
public class FoamDefect {
  static final double FILL = 0.85, JIGGLE = 1e-4, OVERSIZE = 1.5, FORCE_TOL = 1e-11;
  static final double FIT_FROM = 4, P_MIN = 0.2, P_STEP = 0.01;
  static final int P_COUNT = 781, CHUNK = 2048;

  // ---------------------------------------------------------------- parallel loops
  interface Range { void run(int from, int to); }
  interface RangeSum { double run(int from, int to); }
  static void each(int n, Range r) {
    IntStream.range(0, (n + CHUNK - 1) / CHUNK).parallel().forEach(c -> r.run(c * CHUNK, Math.min(n, (c + 1) * CHUNK)));
  }
  /** Summed in a fixed order, so a run repeats exactly. */
  static double sum(int n, RangeSum r) {
    double[] part = new double[(n + CHUNK - 1) / CHUNK];
    IntStream.range(0, part.length).parallel().forEach(c -> part[c] = r.run(c * CHUNK, Math.min(n, (c + 1) * CHUNK)));
    double s = 0;
    for (double p : part) s += p;
    return s;
  }
  static double dot(double[] a, double[] b, int n) {
    return sum(n, (f, t) -> { double s = 0; for (int i = f; i < t; i++) s += a[i] * b[i]; return s; });
  }
  static double maxAbs(double[] a, int n) {
    return IntStream.range(0, (n + CHUNK - 1) / CHUNK).parallel().mapToDouble(c -> {
      double m = 0;
      for (int i = c * CHUNK; i < Math.min(n, (c + 1) * CHUNK); i++) m = Math.max(m, Math.abs(a[i]));
      return m;
    }).max().orElse(0);
  }

  // ---------------------------------------------------------------- media
  /** Bubbles in space. {@code side} is the period, or 0 for a cloud with no period. */
  record Medium(String name, int seed, double[] x, double[] radius, double side, double meanRadius) {
    int size() { return radius.length; }
  }

  static Medium fcc(double reach) {
    double a = Math.sqrt(2), r = Math.cbrt(FILL / (Math.sqrt(2) * 4 / 3 * Math.PI));
    int m = (int) Math.ceil(reach / a) + 1;
    List<double[]> at = new ArrayList<>();
    double[][] base = {{0, 0, 0}, {.5, .5, 0}, {.5, 0, .5}, {0, .5, .5}};
    for (int i = -m; i <= m; i++) for (int j = -m; j <= m; j++) for (int k = -m; k <= m; k++) for (double[] b : base) {
      double[] q = {(i + b[0]) * a, (j + b[1]) * a, (k + b[2]) * a};
      if (q[0] * q[0] + q[1] * q[1] + q[2] * q[2] <= reach * reach) at.add(q);
    }
    double[] x = new double[3 * at.size()], rad = new double[at.size()];
    for (int i = 0; i < at.size(); i++) System.arraycopy(at.get(i), 0, x, 3 * i, 3);
    Arrays.fill(rad, r);
    return new Medium("fcc", 0, x, rad, 0, r);
  }

  /** A random start, pushed apart to lowest energy (FIRE). Lengths are then scaled so that the mean contact is 1 long. */
  static Medium glass(int count, int seed) {
    double[][] packed = new double[2][];
    double[] end = pack(count, seed, packed);
    int n = count;
    double[] x = packed[0], r2 = packed[1];
    double side = end[0], worst = end[1];
    int it = (int) end[2];
    int[][] touch = near(x, r2, side, 0);
    int before = n;
    for (int[] keep = firm(touch); keep.length < n; keep = firm(touch)) {
      double[] y = new double[3 * keep.length], s = new double[keep.length];
      for (int i = 0; i < keep.length; i++) { System.arraycopy(x, 3 * keep[i], y, 3 * i, 3); s[i] = r2[keep[i]]; }
      x = y; r2 = s; n = keep.length;
      touch = near(x, r2, side, 0);
    }
    double len = 0;
    int bonds = touch[1].length;
    for (int i = 0; i < n; i++) {
      for (int e = touch[0][i]; e < touch[0][i + 1]; e++) {
        int j = touch[1][e];
        double a = wrap(x[3 * i] - x[3 * j], side), b = wrap(x[3 * i + 1] - x[3 * j + 1], side), c = wrap(x[3 * i + 2] - x[3 * j + 2], side);
        len += Math.sqrt(a * a + b * b + c * c);
      }
    }
    double scale = bonds / len;
    for (int i = 0; i < 3 * n; i++) x[i] *= scale;
    for (int i = 0; i < n; i++) r2[i] *= scale;
    log("glass seed %d: %d bubbles, side %.2f spacings, %.3f neighbours each, %d loose taken out, %d steps, worst force %.1e",
        seed, n, side * scale, (double) bonds / n, before - n, it, worst);
    return new Medium("glass", seed, x, r2, side * scale, 0.6 * scale);
  }

  /** The nodes with at least 4 neighbours. */
  static int[] firm(int[][] nb) {
    return IntStream.range(0, nb[0].length - 1).filter(i -> nb[0][i + 1] - nb[0][i] >= 4).toArray();
  }

  /** Fills in {positions, radii} and returns {side, worst force, steps}. */
  static double[] pack(int n, int seed, double[][] result) {
    Random rnd = new Random(seed);
    double volume = 0;
    double[] rad = new double[n];
    for (int i = 0; i < n; i++) { rad[i] = i % 2 == 0 ? 0.5 : 0.7; volume += 4 * Math.PI / 3 * rad[i] * rad[i] * rad[i]; }
    double side = Math.cbrt(volume / FILL);
    double[][] start = new double[n][];
    for (int i = 0; i < n; i++) start[i] = new double[]{rnd.nextDouble() * side, rnd.nextDouble() * side, rnd.nextDouble() * side};
    // Neighbours in space sit near each other in memory.
    int g = Math.max(1, (int) (side / 2));
    Integer[] order = new Integer[n];
    for (int i = 0; i < n; i++) order[i] = i;
    ToIntFunction<double[]> cell = q -> ((int) (q[0] / side * g) * g + (int) (q[1] / side * g)) * g + (int) (q[2] / side * g);
    int[] key = new int[n];
    for (int i = 0; i < n; i++) key[i] = cell.applyAsInt(start[i]);
    Arrays.sort(order, Comparator.comparingInt(i -> key[i]));
    double[] x = new double[3 * n], r2 = new double[n];
    for (int i = 0; i < n; i++) { System.arraycopy(start[order[i]], 0, x, 3 * i, 3); r2[i] = rad[order[i]]; }
    start = null; order = null;
    double skin = 0.3;
    double[] v = new double[3 * n], f = new double[3 * n], xl = x.clone();
    int[][] list = near(x, r2, side, skin);
    double dt = 0.1, alpha = 0.1, worst = 0;
    int good = 0, it = 0;
    for (; it < 20000; it++) {
      double[] last = xl;
      double moved = IntStream.range(0, (n + CHUNK - 1) / CHUNK).parallel().mapToDouble(q -> {
        double most = 0;
        for (int i = 3 * q * CHUNK; i < 3 * Math.min(n, (q + 1) * CHUNK); i += 3) {
          double a = x[i] - last[i], b = x[i + 1] - last[i + 1], c = x[i + 2] - last[i + 2];
          most = Math.max(most, a * a + b * b + c * c);
        }
        return most;
      }).max().orElse(0);
      if (4 * moved > skin * skin) { list = near(x, r2, side, skin); xl = x.clone(); }
      int[][] nb = list;
      each(n, (from, to) -> {
        for (int i = from; i < to; i++) {
          double fx = 0, fy = 0, fz = 0;
          for (int e = nb[0][i]; e < nb[0][i + 1]; e++) {
            int j = nb[1][e];
            double dx = wrap(x[3 * i] - x[3 * j], side), dy = wrap(x[3 * i + 1] - x[3 * j + 1], side), dz = wrap(x[3 * i + 2] - x[3 * j + 2], side);
            double l = r2[i] + r2[j], d2 = dx * dx + dy * dy + dz * dz;
            if (d2 >= l * l || d2 == 0) continue;
            double s = l / Math.sqrt(d2) - 1;
            fx += s * dx; fy += s * dy; fz += s * dz;
          }
          f[3 * i] = fx; f[3 * i + 1] = fy; f[3 * i + 2] = fz;
        }
      });
      worst = maxAbs(f, 3 * n);
      if (worst < 1e-4) break;
      double power = dot(f, v, 3 * n), vn = Math.sqrt(dot(v, v, 3 * n)), fn = Math.sqrt(dot(f, f, 3 * n));
      if (power > 0) {
        if (++good > 5) { dt = Math.min(dt * 1.1, 0.4); alpha *= 0.99; }
      } else { good = 0; dt *= 0.5; alpha = 0.1; Arrays.fill(v, 0); vn = 0; }
      double h = dt, keep = 1 - alpha, push = alpha * vn / fn + dt;
      each(3 * n, (from, to) -> { for (int i = from; i < to; i++) { v[i] = keep * v[i] + push * f[i]; x[i] += h * v[i]; } });
    }
    result[0] = x; result[1] = r2;
    return new double[]{side, worst, it};
  }

  static double wrap(double d, double side) { return side == 0 ? d : d - side * Math.rint(d / side); }

  /** For each node the others closer than the sum of radii plus {@code skin}: {starts, others}. */
  static int[][] near(double[] x, double[] r, double side, double skin) {
    int n = r.length;
    double big = 0;
    double[] lo = {0, 0, 0};
    for (double q : r) big = Math.max(big, q);
    // One outsized bubble should not make every cell large: it is searched for over more cells.
    double usual = 0;
    double[] sorted = r.clone();
    Arrays.sort(sorted);
    usual = n > 1 ? sorted[n - 2] : big;
    double reach = 2 * usual + skin, span = side;
    if (side == 0) {
      double[] hi = {-1e300, -1e300, -1e300};
      Arrays.fill(lo, 1e300);
      for (int i = 0; i < 3 * n; i++) { lo[i % 3] = Math.min(lo[i % 3], x[i]); hi[i % 3] = Math.max(hi[i % 3], x[i]); }
      span = 1e-9 + Math.max(hi[0] - lo[0], Math.max(hi[1] - lo[1], hi[2] - lo[2]));
    }
    int g = Math.max(1, (int) (span / reach));
    double w = span / g;
    int[] cell = new int[n], head = new int[g * g * g + 1], in = new int[n];
    for (int i = 0; i < n; i++) {
      int c = 0;
      for (int k = 0; k < 3; k++) {
        double q = x[3 * i + k] - lo[k];
        if (side != 0) q -= side * Math.floor(q / side);
        c = c * g + Math.min(g - 1, (int) (q / w));
      }
      cell[i] = c;
      head[c + 1]++;
    }
    for (int c = 0; c < g * g * g; c++) head[c + 1] += head[c];
    int[] fill = Arrays.copyOf(head, g * g * g);
    for (int i = 0; i < n; i++) in[fill[cell[i]]++] = i;
    int[] start = new int[n + 1];
    int[][] parts = new int[(n + CHUNK - 1) / CHUNK][];
    final double top = big;
    IntStream.range(0, parts.length).parallel().forEach(q -> {
      int[] out = new int[CHUNK * 24];
      int m = 0;
      for (int i = q * CHUNK; i < Math.min(n, (q + 1) * CHUNK); i++) {
        int before = m, ci = cell[i], cz = ci % g, cy = ci / g % g, cx = ci / g / g;
        int far = (int) Math.ceil((r[i] + top + skin) / w);
        if (side != 0 && 2 * far + 1 > g) throw new IllegalStateException("packing too small");
        for (int a = -far; a <= far; a++) for (int b = -far; b <= far; b++) for (int c = -far; c <= far; c++) {
          int u = cx + a, s = cy + b, t = cz + c;
          if (side != 0) { u = Math.floorMod(u, g); s = Math.floorMod(s, g); t = Math.floorMod(t, g); }
          else if (u < 0 || s < 0 || t < 0 || u >= g || s >= g || t >= g) continue;
          int k = (u * g + s) * g + t;
          for (int e = head[k]; e < head[k + 1]; e++) {
            int j = in[e];
            if (j == i) continue;
            double dx = wrap(x[3 * i] - x[3 * j], side), dy = wrap(x[3 * i + 1] - x[3 * j + 1], side), dz = wrap(x[3 * i + 2] - x[3 * j + 2], side);
            double l = r[i] + r[j] + skin;
            if (dx * dx + dy * dy + dz * dz < l * l) {
              if (m == out.length) out = Arrays.copyOf(out, 2 * m);
              out[m++] = j;
            }
          }
        }
        start[i + 1] = m - before;
      }
      parts[q] = Arrays.copyOf(out, m);
    });
    for (int i = 0; i < n; i++) start[i + 1] += start[i];
    int[] other = new int[start[n]];
    for (int q = 0; q < parts.length; q++) System.arraycopy(parts[q], 0, other, start[q * CHUNK], parts[q].length);
    return new int[][]{start, other};
  }

  // ---------------------------------------------------------------- a ball cut from a medium
  /** The first {@code free} nodes can move, the rest are the wall. Positions are measured from the defect. */
  record Ball(double[] x, double[] radius, int free, int[] start, int[] other) {
    int size() { return radius.length; }
    double r(int i) { return Math.sqrt(x[3 * i] * x[3 * i] + x[3 * i + 1] * x[3 * i + 1] + x[3 * i + 2] * x[3 * i + 2]); }
  }

  static Ball cut(Medium m, double[] centre, double R) {
    double reach = R + 2.2 * Arrays.stream(m.radius).max().getAsDouble();
    if (m.side != 0 && 2 * reach > m.side) throw new IllegalStateException("packing too small: " + m.side);
    int n = m.size();
    List<double[]> in = new ArrayList<>(), wall = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      double a = wrap(m.x[3 * i] - centre[0], m.side), b = wrap(m.x[3 * i + 1] - centre[1], m.side), c = wrap(m.x[3 * i + 2] - centre[2], m.side);
      double d = Math.sqrt(a * a + b * b + c * c);
      if (d <= reach) (d <= R ? in : wall).add(new double[]{a, b, c, m.radius[i]});
    }
    int free = in.size();
    in.addAll(wall);
    double[] x = new double[3 * in.size()], r = new double[in.size()];
    for (int i = 0; i < r.length; i++) { System.arraycopy(in.get(i), 0, x, 3 * i, 3); r[i] = in.get(i)[3]; }
    int[][] nb = near(x, r, 0, 0);
    return new Ball(x, r, free, nb[0], nb[1]);
  }

  static int nearest(Medium m, double[] p) {
    int best = -1;
    double d = 1e300;
    for (int i = 0; i < m.size(); i++) {
      double a = wrap(m.x[3 * i] - p[0], m.side), b = wrap(m.x[3 * i + 1] - p[1], m.side), c = wrap(m.x[3 * i + 2] - p[2], m.side);
      double q = a * a + b * b + c * c;
      if (q < d) { d = q; best = i; }
    }
    return best;
  }

  /** The roomiest of many random points within 2 spacings of p. */
  static double[] hole(Medium m, double[] p, long seed) {
    List<double[]> around = new ArrayList<>();
    for (int i = 0; i < m.size(); i++) {
      double a = wrap(m.x[3 * i] - p[0], m.side), b = wrap(m.x[3 * i + 1] - p[1], m.side), c = wrap(m.x[3 * i + 2] - p[2], m.side);
      if (a * a + b * b + c * c < 25) around.add(new double[]{a, b, c, m.radius[i]});
    }
    Random rnd = new Random(seed);
    double[] best = null;
    double room = -1e300;
    for (int t = 0; t < 200000; t++) {
      double[] q = {4 * rnd.nextDouble() - 2, 4 * rnd.nextDouble() - 2, 4 * rnd.nextDouble() - 2};
      if (q[0] * q[0] + q[1] * q[1] + q[2] * q[2] > 4) continue;
      double here = 1e300;
      for (double[] s : around) here = Math.min(here, Math.sqrt((q[0] - s[0]) * (q[0] - s[0]) + (q[1] - s[1]) * (q[1] - s[1]) + (q[2] - s[2]) * (q[2] - s[2])) - s[3]);
      if (here > room) { room = here; best = q; }
    }
    return new double[]{p[0] + best[0], p[1] + best[1], p[2] + best[2]};
  }

  /** The same ball with a defect at its centre. An extra bubble comes first in memory, so that it is free to move. */
  static Ball defect(Ball b, String kind, double meanRadius) {
    int n = b.size();
    if (kind.equals("extra")) {
      double[] x = new double[3 * n + 3], r = new double[n + 1];
      System.arraycopy(b.x, 0, x, 3, 3 * n);
      System.arraycopy(b.radius, 0, r, 1, n);
      r[0] = meanRadius;
      int[] start = new int[n + 2], other = Arrays.stream(b.other).map(j -> j + 1).toArray();
      System.arraycopy(b.start, 0, start, 1, n + 1);
      return join(new Ball(x, r, b.free + 1, start, other), x);
    }
    int centre = 0;
    for (int i = 0; i < n; i++) if (b.r(i) < b.r(centre)) centre = i;
    if (b.r(centre) > 0.1) throw new IllegalStateException("no bubble at the centre");
    if (kind.equals("oversized")) {
      double[] r = b.radius.clone();
      r[centre] *= OVERSIZE;
      return join(new Ball(b.x, r, b.free, b.start, b.other), b.x);
    }
    // missing: it stays in memory, joined to nothing
    double[] r = b.radius.clone();
    r[centre] = 0; // so that nothing can overlap it
    int[] start = new int[n + 1], other = new int[b.other.length];
    int m = 0;
    for (int i = 0; i < n; i++) {
      for (int e = b.start[i]; e < b.start[i + 1]; e++) if (i != centre && b.other[e] != centre) other[m++] = b.other[e];
      start[i + 1] = m;
    }
    return new Ball(b.x, r, b.free, start, Arrays.copyOf(other, m));
  }

  // ---------------------------------------------------------------- Model A: relax the springs
  static double energy(Ball b, double[] x, double[] grad) {
    int[] st = b.start, ot = b.other;
    return sum(b.free, (from, to) -> {
      double s = 0;
      for (int i = from; i < to; i++) {
        double gx = 0, gy = 0, gz = 0;
        for (int e = st[i]; e < st[i + 1]; e++) {
          int j = ot[e];
          double dx = x[3 * i] - x[3 * j], dy = x[3 * i + 1] - x[3 * j + 1], dz = x[3 * i + 2] - x[3 * j + 2];
          double r = Math.sqrt(dx * dx + dy * dy + dz * dz), l = b.radius[i] + b.radius[j], q = 1 - l / r;
          s += (j < b.free ? 0.25 : 0.5) * (r - l) * (r - l);
          gx += q * dx; gy += q * dy; gz += q * dz;
        }
        grad[3 * i] = gx; grad[3 * i + 1] = gy; grad[3 * i + 2] = gz;
      }
      return s;
    });
  }

  /** How much the energy changes when every free node moves by d, summed bond by bond so that small changes are not rounded away. */
  static double change(Ball b, double[] x, double[] d) {
    return sum(b.free, (from, to) -> {
      double s = 0;
      for (int i = from; i < to; i++) for (int e = b.start[i]; e < b.start[i + 1]; e++) {
        int j = b.other[e];
        double dot = 0, dd = 0, rr = 0;
        for (int k = 0; k < 3; k++) {
          double a = x[3 * i + k] - x[3 * j + k], q = d[3 * i + k] - (j < b.free ? d[3 * j + k] : 0);
          dot += a * q; dd += q * q; rr += a * a;
        }
        double r = Math.sqrt(rr), after = Math.sqrt(rr + 2 * dot + dd), l = b.radius[i] + b.radius[j];
        s += (j < b.free ? 0.25 : 0.5) * (2 * dot + dd) * (1 - 2 * l / (r + after));
      }
      return s;
    });
  }

  record Relaxed(double[] x, double worst, int newton, int cg) {}

  /** Newton steps, each found by conjugate gradients inside a trust region (Steihaug), on the full nonlinear energy. */
  static Relaxed relax(Ball b, double[] from) {
    int m = 3 * b.free, inner = 0, step = 0;
    double[] x = from.clone(), g = new double[m], trial = x.clone(), gt = new double[m];
    double[] d = new double[m], res = new double[m], p = new double[m], hp = new double[m];
    double[] side = new double[b.start[b.free]], nx = new double[3 * side.length];
    double e = energy(b, x, g), delta = 0.2;
    for (; step < 200 && maxAbs(g, m) > FORCE_TOL; step++) {
      double[] at = x;
      each(b.free, (f, t) -> {
        for (int i = f; i < t; i++) for (int k = b.start[i]; k < b.start[i + 1]; k++) {
          int j = b.other[k];
          double dx = at[3 * i] - at[3 * j], dy = at[3 * i + 1] - at[3 * j + 1], dz = at[3 * i + 2] - at[3 * j + 2];
          double r = Math.sqrt(dx * dx + dy * dy + dz * dz), q = (b.radius[i] + b.radius[j]) / r, w = Math.sqrt(q) / r;
          side[k] = 1 - q;
          nx[3 * k] = w * dx; nx[3 * k + 1] = w * dy; nx[3 * k + 2] = w * dz;
        }
      });
      double gn = Math.sqrt(dot(g, g, m)), stop = gn * Math.max(1e-6, Math.min(0.1, Math.sqrt(gn)));
      Arrays.fill(d, 0);
      for (int i = 0; i < m; i++) { res[i] = -g[i]; p[i] = -g[i]; }
      double rr = gn * gn, model = 0;
      boolean edge = false;
      for (int c = 0; c < 20000 && Math.sqrt(rr) > stop; c++, inner++) {
        each(b.free, (f, t) -> {
          for (int i = f; i < t; i++) {
            double ax = 0, ay = 0, az = 0;
            for (int k = b.start[i]; k < b.start[i + 1]; k++) {
              int j = b.other[k];
              double vx = p[3 * i], vy = p[3 * i + 1], vz = p[3 * i + 2];
              if (j < b.free) { vx -= p[3 * j]; vy -= p[3 * j + 1]; vz -= p[3 * j + 2]; }
              double along = nx[3 * k] * vx + nx[3 * k + 1] * vy + nx[3 * k + 2] * vz;
              ax += side[k] * vx + along * nx[3 * k]; ay += side[k] * vy + along * nx[3 * k + 1]; az += side[k] * vz + along * nx[3 * k + 2];
            }
            hp[3 * i] = ax; hp[3 * i + 1] = ay; hp[3 * i + 2] = az;
          }
        });
        double curve = dot(p, hp, m), dd = dot(d, d, m), dp = dot(d, p, m), pp = dot(p, p, m);
        double a = rr / curve;
        if (curve <= 0 || dd + 2 * a * dp + a * a * pp > delta * delta) {
          a = (-dp + Math.sqrt(dp * dp + pp * (delta * delta - dd))) / pp;
          edge = true;
        }
        double al = a;
        each(m, (f, t) -> { for (int i = f; i < t; i++) { d[i] += al * p[i]; res[i] -= al * hp[i]; } });
        if (edge) { inner++; break; }
        double next = dot(res, res, m), beta = next / rr;
        rr = next;
        each(m, (f, t) -> { for (int i = f; i < t; i++) p[i] = res[i] + beta * p[i]; });
      }
      // model change = g.d + d.H.d / 2, with H.d = -g - res
      model = 0.5 * (dot(g, d, m) - dot(res, d, m));
      for (int i = 0; i < m; i++) trial[i] = x[i] + d[i];
      double et = energy(b, trial, gt), change = change(b, x, d), ratio = change / model;
      boolean tiny = Math.abs(model) < 1e-15 * Math.sqrt(m * dot(d, d, m));
      if (tiny ? dot(gt, gt, m) < gn * gn : ratio > 0.1) {
        double[] s = x; x = trial; trial = s;
        System.arraycopy(x, 0, trial, 0, x.length);
        s = g; g = gt; gt = s;
        e = et;
        if (ratio > 0.75 && edge) delta *= 2;
      } else if (tiny) delta = 0.25 * Math.min(delta, Math.sqrt(dot(d, d, m)));
      if (!tiny && ratio < 0.25) delta = 0.25 * Math.min(delta, Math.sqrt(dot(d, d, m)));
    }
    return new Relaxed(x, maxAbs(g, m), step, inner);
  }

  /** Relaxes, joins any pair that overlaps and is not joined, and repeats until there is none. */
  static Ball rest(Ball b, double[] from, Relaxed[] end) {
    int newton = 0, cg = 0;
    while (true) {
      Relaxed r = relax(b, from);
      newton += r.newton; cg += r.cg;
      end[0] = new Relaxed(r.x, r.worst, newton, cg);
      Ball more = join(b, r.x);
      if (more.other.length == b.other.length) return b;
      b = more;
      from = r.x;
    }
  }
  static Ball join(Ball b, double[] x) {
    int[][] nb = near(x, b.radius, 0, 0);
    int n = b.size(), m = 0;
    int[] start = new int[n + 1], other = new int[nb[1].length + b.other.length];
    for (int i = 0; i < n; i++) {
      int first = m;
      for (int e = b.start[i]; e < b.start[i + 1]; e++) other[m++] = b.other[e];
      int listed = m;
      for (int e = nb[0][i]; e < nb[0][i + 1]; e++) {
        boolean have = false;
        for (int k = first; k < listed; k++) have |= other[k] == nb[1][e];
        if (!have) other[m++] = nb[1][e];
      }
      start[i + 1] = m;
    }
    return new Ball(b.x, b.radius, b.free, start, Arrays.copyOf(other, m));
  }

  /** Change in density at each free node: the linear map that best takes its neighbour vectors from before to after. */
  static double[] denser(Ball b, double[] before, double[] after) {
    double[] out = new double[b.free];
    each(b.free, (f, t) -> {
      for (int i = f; i < t; i++) {
        double[] v = new double[9], w = new double[9];
        for (int e = b.start[i]; e < b.start[i + 1]; e++) {
          int j = b.other[e];
          for (int p = 0; p < 3; p++) for (int q = 0; q < 3; q++) {
            double old = before[3 * j + q] - before[3 * i + q];
            v[3 * p + q] += (before[3 * j + p] - before[3 * i + p]) * old;
            w[3 * p + q] += (after[3 * j + p] - after[3 * i + p]) * old;
          }
        }
        out[i] = det(v) / det(w) - 1;
      }
    });
    return out;
  }
  static double det(double[] a) {
    return a[0] * (a[4] * a[8] - a[5] * a[7]) - a[1] * (a[3] * a[8] - a[5] * a[6]) + a[2] * (a[3] * a[7] - a[4] * a[6]);
  }

  // ---------------------------------------------------------------- Model B: settle a debt
  /**
   * Heights from which {@code spare[i]} runs out of each node along plain links, one unit per unit of height difference:
   * the equations Debts.settle solves. Only fixed up to a constant, here a mean of 0. Links lead only to nodes below n.
   */
  static double[] settle(int n, int[] start, int[] other, double[] spare, double[] from) {
    double[] h = from.clone(), r = new double[n], p = new double[n], q = new double[n];
    apply(n, start, other, h, q);
    for (int i = 0; i < n; i++) { r[i] = spare[i] - q[i]; p[i] = r[i]; }
    double rr = dot(r, r, n), stop = 1e-26 * Math.max(rr, dot(spare, spare, n));
    for (int c = 0; c < 50000 && rr > stop; c++) {
      apply(n, start, other, p, q);
      double a = rr / dot(p, q, n);
      each(n, (f, t) -> { for (int i = f; i < t; i++) { h[i] += a * p[i]; r[i] -= a * q[i]; } });
      double next = dot(r, r, n), beta = next / rr;
      rr = next;
      each(n, (f, t) -> { for (int i = f; i < t; i++) p[i] = r[i] + beta * p[i]; });
    }
    double mean = Arrays.stream(h).sum() / n;
    for (int i = 0; i < n; i++) h[i] -= mean;
    return h;
  }
  static void apply(int n, int[] start, int[] other, double[] h, double[] out) {
    each(n, (f, t) -> {
      for (int i = f; i < t; i++) {
        double s = 0;
        for (int e = start[i]; e < start[i + 1]; e++) s += h[i] - h[other[e]];
        out[i] = s;
      }
    });
  }

  record Graph(Ball ball, int[] start, int[] other, double[] spare) {}

  /** The links inside the ball, a debt of 1 at the centre, and its repayment shared by the nodes with a neighbour outside. */
  static Graph debt(Ball b) {
    int n = b.free, m = 0, centre = 0, rim = 0;
    int[] start = new int[n + 1], other = new int[b.start[n]];
    boolean[] outer = new boolean[n];
    for (int i = 0; i < n; i++) {
      for (int e = b.start[i]; e < b.start[i + 1]; e++) if (b.other[e] < n) other[m++] = b.other[e]; else outer[i] = true;
      start[i + 1] = m;
      if (outer[i]) rim++;
      if (b.r(i) < b.r(centre)) centre = i;
    }
    double[] spare = new double[n];
    for (int i = 0; i < n; i++) if (outer[i]) spare[i] = 1.0 / rim;
    spare[centre] -= 1;
    return new Graph(b, start, Arrays.copyOf(other, m), spare);
  }

  // ---------------------------------------------------------------- measuring
  /** One shell of one or more runs. {@code pow[k]} is the mean of r^-p over its nodes, for each p searched. */
  static class Shell implements java.io.Serializable {
    double r, plain, even, se, total, smooth;
    double[] pow = new double[P_COUNT];
    int n;
  }

  static final int L_MAX = 6;
  /** Real spherical harmonics to l = 6, each with mean square 1 over the sphere. */
  static double[] harmonics(double x, double y, double z) {
    double[] out = new double[(L_MAX + 1) * (L_MAX + 1)];
    double r = Math.sqrt(x * x + y * y + z * z), ct = z / r, s = Math.sqrt(Math.max(0, 1 - ct * ct)), phi = Math.atan2(y, x);
    double pmm = 1;
    for (int m = 0; m <= L_MAX; m++) {
      if (m > 0) pmm *= (2 * m - 1) * s;
      double a = 0, b = pmm;
      for (int l = m; l <= L_MAX; l++) {
        if (l > m) { double c = ((2 * l - 1) * ct * b - (l + m - 1) * a) / (l - m); a = b; b = c; }
        double norm = (2 * l + 1) * (m == 0 ? 1 : 2);
        for (int k = l - m + 1; k <= l + m; k++) norm /= k;
        out[l * l + l + m] = Math.sqrt(norm) * b * Math.cos(m * phi);
        if (m > 0) out[l * l + l - m] = Math.sqrt(norm) * b * Math.sin(m * phi);
      }
    }
    return out;
  }

  /** Shells one spacing wide. Nodes where the value is not a number (loose ones) are left out. */
  static List<Shell> shells(Ball b, double[] value, int upTo) {
    List<List<Integer>> in = new ArrayList<>();
    for (int k = 0; k < upTo; k++) in.add(new ArrayList<>());
    for (int i = 0; i < b.free; i++) {
      int k = (int) b.r(i);
      if (k < upTo && !Double.isNaN(value[i]) && !Double.isInfinite(value[i])) in.get(k).add(i);
    }
    return new ArrayList<>(in.stream().parallel().map(ids -> shell(b, value, ids)).toList());
  }

  static Shell shell(Ball b, double[] value, List<Integer> ids) {
    Shell s = new Shell();
    int n = s.n = ids.size();
    if (n == 0) return s;
    for (int i : ids) { s.r += b.r(i) / n; s.plain += value[i] / n; }
    for (int i : ids) {
      double q = Math.pow(b.r(i), -P_MIN), f = Math.pow(b.r(i), -P_STEP);
      for (int k = 0; k < P_COUNT; k++, q *= f) s.pow[k] += q / n;
    }
    if (n < 60) { s.even = Double.NaN; s.se = Double.NaN; return s; }
    // Radial trend (quadratic within the shell) alone, then with the harmonics.
    double[] flat = leastSquares(b, value, ids, s.r, 0);
    double ss = 0;
    for (int i : ids) { double e = b.r(i) - s.r, y = value[i] - flat[0] - flat[1] * e - flat[2] * e * e; ss += y * y; }
    s.total = Math.sqrt(ss / (n - 3));
    s.se = s.total / Math.sqrt(n);
    double[] c = leastSquares(b, value, ids, s.r, L_MAX);
    double spread = 0;
    for (int i : ids) spread += (b.r(i) - s.r) * (b.r(i) - s.r) / n;
    s.even = c[0] + c[2] * spread;
    double q = 0;
    for (int k = 3; k < c.length; k++) q += c[k] * c[k];
    s.smooth = Math.sqrt(q);
    return s;
  }

  static double[] leastSquares(Ball b, double[] value, List<Integer> ids, double r0, int lMax) {
    int m = 3 + (lMax + 1) * (lMax + 1) - 1;
    double[][] a = new double[m][m + 1];
    double[] row = new double[m];
    for (int i : ids) {
      double e = b.r(i) - r0;
      row[0] = 1; row[1] = e; row[2] = e * e;
      if (lMax > 0) System.arraycopy(harmonics(b.x[3 * i], b.x[3 * i + 1], b.x[3 * i + 2]), 1, row, 3, m - 3);
      for (int p = 0; p < m; p++) { for (int q = 0; q < m; q++) a[p][q] += row[p] * row[q]; a[p][m] += row[p] * value[i]; }
    }
    // A lattice shell can fail to tell some harmonics apart. A trace of ridge then picks the smallest answer.
    for (int p = 3; p < m; p++) a[p][p] += 1e-9 * ids.size();
    return solve(a);
  }
  static double[] solve(double[][] a) {
    int m = a.length;
    for (int c = 0; c < m; c++) {
      int best = c;
      for (int i = c + 1; i < m; i++) if (Math.abs(a[i][c]) > Math.abs(a[best][c])) best = i;
      double[] t = a[c]; a[c] = a[best]; a[best] = t;
      for (int i = 0; i < m; i++) if (i != c && a[i][c] != 0) {
        double f = a[i][c] / a[c][c];
        for (int k = c; k <= m; k++) a[i][k] -= f * a[c][k];
      }
    }
    double[] out = new double[m];
    for (int i = 0; i < m; i++) out[i] = a[i][m] / a[i][i];
    return out;
  }

  /** The mean over seeds, shell by shell. */
  static List<Shell> pool(List<List<Shell>> runs) {
    List<Shell> out = new ArrayList<>();
    double k = runs.size();
    for (int i = 0; i < runs.get(0).size(); i++) {
      Shell s = new Shell();
      double var = 0, tot = 0, smo = 0;
      for (List<Shell> run : runs) {
        Shell q = run.get(i);
        s.n += q.n; s.r += q.r / k; s.plain += q.plain / k; s.even += q.even / k;
        var += q.se * q.se; tot += q.total * q.total / k; smo += q.smooth * q.smooth / k;
        for (int j = 0; j < P_COUNT; j++) s.pow[j] += q.pow[j] / k;
      }
      s.se = Math.sqrt(var) / k; s.total = Math.sqrt(tot); s.smooth = Math.sqrt(smo);
      out.add(s);
    }
    return out;
  }

  record Fit(double p, double low, double high, double a, double c, double misfit, boolean found) {
    boolean edge() { return low <= P_MIN + 1e-9 || high >= P_MIN + P_STEP * (P_COUNT - 1) - 1e-9; }
    String text() {
      String verdict = !found ? "no falloff detected" : edge() ? "undetermined" : "";
      return String.format("p=%.2f [%.2f, %.2f] a=%.3e c=%.3e misfit=%.2f %s", p, low, high, a, c, misfit, verdict);
    }
  }

  // 95% points of F with 1 and with 2 on top, by degrees of freedom below.
  static double f1(int d) { return at(d, new double[]{161.4, 18.51, 10.13, 7.71, 6.61, 5.99, 5.59, 5.32, 5.12, 4.96, 4.84, 4.75, 4.67, 4.60, 4.54, 4.49, 4.45, 4.41, 4.38, 4.35}); }
  static double f2(int d) { return at(d, new double[]{199.5, 19.0, 9.55, 6.94, 5.79, 5.14, 4.74, 4.46, 4.26, 4.10, 3.98, 3.89, 3.81, 3.74, 3.68, 3.63, 3.59, 3.55, 3.52, 3.49}); }
  static double at(int d, double[] t) { return t[Math.min(d, t.length) - 1]; }

  /** {@code a * base + c * mean(r^-p)}, where base is 1, or r for a displacement. Also c at every p, for the csv. */
  static Fit fit(List<Shell> all, int from, int to, ToDoubleFunction<Shell> value, boolean displacement, double[][] everyP) {
    List<Shell> use = all.subList(from, to);
    int n = use.size(), best = 0;
    double[] ss = new double[P_COUNT];
    double[][] ac = new double[P_COUNT][];
    double byy = 0, bb = 0, yy = 0;
    for (Shell s : use) {
      double w = 1 / (s.se * s.se), b = displacement ? s.r : 1, y = value.applyAsDouble(s);
      byy += w * b * y; bb += w * b * b; yy += w * y * y;
    }
    double ss0 = yy - byy * byy / bb;
    for (int k = 0; k < P_COUNT; k++) {
      double xx = 0, bx = 0, xy = 0;
      for (Shell s : use) {
        double w = 1 / (s.se * s.se), b = displacement ? s.r : 1;
        xx += w * s.pow[k] * s.pow[k]; bx += w * b * s.pow[k]; xy += w * s.pow[k] * value.applyAsDouble(s);
      }
      double d = xx * bb - bx * bx, c = (xy * bb - bx * byy) / d, a = (byy * xx - bx * xy) / d;
      ac[k] = new double[]{a, c, Math.sqrt(bb / d)};
      for (Shell s : use) {
        double e = (value.applyAsDouble(s) - a * (displacement ? s.r : 1) - c * s.pow[k]) / s.se;
        ss[k] += e * e;
      }
      if (ss[k] < ss[best]) best = k;
    }
    int dof = n - 3;
    double scale = Math.max(1, ss[best] / dof), limit = ss[best] + scale * f1(dof);
    int lo = best, hi = best;
    for (int k = 0; k < P_COUNT; k++) if (ss[k] <= limit) { lo = Math.min(lo, k); hi = Math.max(hi, k); }
    if (everyP != null) for (int k = 0; k < P_COUNT; k++) {
      double sk = Math.max(1, ss[k] / (dof + 1));
      everyP[k] = new double[]{P_MIN + k * P_STEP, ac[k][0], ac[k][1], ac[k][2] * Math.sqrt(sk * f1(dof + 1)), ss[k] / (dof + 1)};
    }
    return new Fit(P_MIN + best * P_STEP, P_MIN + lo * P_STEP, P_MIN + hi * P_STEP, ac[best][0], ac[best][1], ss[best] / dof,
        (ss0 - ss[best]) / 2 / scale > f2(dof));
  }

  /** Straight line through log value against log r: {p, 95% either way, c}. */
  static double[] slope(List<Shell> all, int from, int to, ToDoubleFunction<Shell> value) {
    int n = to - from;
    double mx = 0, my = 0, xx = 0, xy = 0, ss = 0;
    for (Shell s : all.subList(from, to)) { mx += Math.log(s.r) / n; my += Math.log(value.applyAsDouble(s)) / n; }
    for (Shell s : all.subList(from, to)) { double x = Math.log(s.r) - mx; xx += x * x; xy += x * (Math.log(value.applyAsDouble(s)) - my); }
    double b = xy / xx;
    for (Shell s : all.subList(from, to)) { double e = Math.log(value.applyAsDouble(s)) - my - b * (Math.log(s.r) - mx); ss += e * e; }
    return new double[]{-b, Math.sqrt(ss / (n - 2) / xx * f1(n - 2)), Math.exp(my - b * mx)};
  }

  // ---------------------------------------------------------------- the runs
  static PrintWriter LOG;
  static void log(String f, Object... a) {
    String s = String.format(f, a);
    System.out.println(s);
    if (LOG != null) { LOG.println(s); LOG.flush(); }
  }

  /** Everything measured, by "model medium case quantity size", a list over seeds. */
  static final Map<String, List<List<Shell>>> RUNS = new LinkedHashMap<>();
  static void keep(String key, List<Shell> s) { RUNS.computeIfAbsent(key, k -> new ArrayList<>()).add(s); }

  static void study(Medium m, int[] sizes) {
    double[] mid = m.side == 0 ? new double[3] : new double[]{m.side / 2, m.side / 2, m.side / 2};
    int c = nearest(m, mid);
    double[] node = {m.x[3 * c], m.x[3 * c + 1], m.x[3 * c + 2]};
    double[] gap = m.side == 0 ? new double[]{Math.sqrt(2) / 2, 0, 0} : hole(m, node, m.seed);
    for (int size : sizes) {
      double R = size / 2.0;
      for (String kinds : new String[]{"control,oversized,missing", "control at hole,extra"}) {
        boolean atHole = kinds.contains("hole");
        Ball ball = cut(m, atHole ? gap : node, R);
        long t0 = System.nanoTime();
        Relaxed[] got = new Relaxed[1];
        ball = rest(ball, ball.x, got);
        Relaxed ref = got[0];
        ball = new Ball(ref.x, ball.radius, ball.free, ball.start, ball.other);
        log("A %s seed %d size %d: %d free nodes, reference relaxed: worst force %.1e, %d Newton, %d inner, %.0f s",
            m.name, m.seed, size, ball.free, ref.worst, ref.newton, ref.cg, (System.nanoTime() - t0) / 1e9);
        for (String kind : kinds.split(",")) {
          t0 = System.nanoTime();
          boolean control = kind.startsWith("control");
          Ball d = control ? ball : defect(ball, kind, m.meanRadius);
          int extra = d.size() - ball.size();
          double[] from = new double[3 * d.size()];
          System.arraycopy(ref.x, 0, from, 3 * extra, ref.x.length);
          Random rnd = new Random(1000 + m.seed);
          for (int i = 0; i < 3 * d.free; i++) from[i] += JIGGLE * (2 * rnd.nextDouble() - 1);
          int joined = d.other.length;
          joined = rest(d, from, got).other.length - joined;
          Relaxed end = got[0];
          double[] after = Arrays.copyOfRange(end.x, 3 * extra, end.x.length);
          double[] rho = denser(ball, ref.x, after), out = new double[ball.free];
          double most = 0, where = 0;
          for (int i = 0; i < ball.free; i++) {
            double r = ball.r(i), u = 0;
            for (int k = 0; k < 3; k++) u += (after[3 * i + k] - ref.x[3 * i + k]) * ball.x[3 * i + k] / r;
            out[i] = r == 0 || ball.start[i] == ball.start[i + 1] ? Double.NaN : u;
            if (r > 0 && Math.abs(rho[i]) > most) { most = Math.abs(rho[i]); where = r; }
          }
          log("A %s seed %d size %d %s: worst force %.1e, %d Newton, %d inner, %d joined later, largest density change %.2e at r = %.1f, %.0f s",
              m.name, m.seed, size, kind, end.worst, end.newton, end.cg, joined / 2, most, where, (System.nanoTime() - t0) / 1e9);
          int upTo = (int) R;
          keep("A " + m.name + "|" + kind + "|density|" + size, shells(ball, rho, upTo));
          keep("A " + m.name + "|" + kind + "|outward|" + size, shells(ball, out, upTo));
        }
        if (!atHole) {
          t0 = System.nanoTime();
          Graph g = debt(ball);
          double[] h = settle(ball.free, g.start, g.other, g.spare, new double[ball.free]);
          double[] check = new double[ball.free];
          apply(ball.free, g.start, g.other, h, check);
          double off = 0;
          for (int i = 0; i < ball.free; i++) off = Math.max(off, Math.abs(check[i] - g.spare[i]));
          Random rnd = new Random(2000 + m.seed);
          double[] any = rnd.doubles(ball.free).toArray();
          double[] none = settle(ball.free, g.start, g.other, new double[ball.free], any);
          for (int i = 0; i < ball.free; i++) if (g.start[i] == g.start[i + 1]) h[i] = none[i] = Double.NaN;
          double big = 0;
          for (double q : none) if (!Double.isNaN(q)) big = Math.max(big, Math.abs(q));
          log("B %s seed %d size %d: worst imbalance %.1e; control, largest height left %.1e, %.0f s",
              m.name, m.seed, size, off, big, (System.nanoTime() - t0) / 1e9);
          keep("B " + m.name + "|debt|height|" + size, shells(ball, h, (int) R));
          keep("B " + m.name + "|control|height|" + size, shells(ball, none, (int) R));
        }
      }
    }
  }

  public static void main(String[] args) throws Exception {
    Locale.setDefault(Locale.ROOT);
    Path dir = Path.of(args[0]);
    Path raw = dir.resolve("raw");
    Files.createDirectories(raw);
    if (args[1].equals("report")) {
      LOG = new PrintWriter(Files.newBufferedWriter(dir.resolve("report.txt")));
      try (var list = Files.list(raw)) {
        for (Path p : list.sorted().toList()) try (var in = new java.io.ObjectInputStream(new java.io.BufferedInputStream(Files.newInputStream(p)))) {
          @SuppressWarnings("unchecked") var part = (Map<String, List<List<Shell>>>) in.readObject();
          part.forEach((k, v) -> RUNS.computeIfAbsent(k, q -> new ArrayList<>()).addAll(v));
        }
      }
      report(dir);
    } else {
      int[] sizes = Arrays.stream(args[1].split(",")).mapToInt(Integer::parseInt).toArray();
      int seed = Integer.parseInt(args[2]), largest = Arrays.stream(sizes).max().getAsInt();
      LOG = new PrintWriter(Files.newBufferedWriter(dir.resolve("log-" + seed + ".txt")));
      // Enough bubbles that the largest ball fits: a spacing is about 1.1 small bubbles, and 0.867 fit in a unit cube.
      double side = (largest + 8) * 1.13;
      study(seed == 0 ? fcc(largest / 2.0 + 3) : glass((int) (0.867 * side * side * side), seed), sizes);
      try (var out = new java.io.ObjectOutputStream(new java.io.BufferedOutputStream(Files.newOutputStream(raw.resolve(seed + ".bin"))))) {
        out.writeObject(new LinkedHashMap<>(RUNS));
      }
    }
    LOG.close();
  }

  static void report(Path dir) throws Exception {
    try (PrintWriter shells = new PrintWriter(Files.newBufferedWriter(dir.resolve("shells.csv")));
         PrintWriter fits = new PrintWriter(Files.newBufferedWriter(dir.resolve("fits.csv")));
         PrintWriter scan = new PrintWriter(Files.newBufferedWriter(dir.resolve("scan.csv")))) {
      shells.println("medium,case,quantity,size,seed,r,nodes,plain_mean,balanced_mean,std_error,rms_total,rms_smooth");
      fits.println("medium,case,quantity,size,seed,average,p,low,high,offset,amplitude,misfit,falloff_found,at_search_edge");
      scan.println("medium,case,quantity,size,average,p,offset,amplitude,plus_minus,misfit");
      for (var run : RUNS.entrySet()) {
        String key = run.getKey().replace('|', ',');
        int size = Integer.parseInt(key.substring(key.lastIndexOf(',') + 1)), to = size / 4;
        boolean u = key.contains("outward");
        List<List<Shell>> all = new ArrayList<>(run.getValue());
        int count = all.size();
        all.add(pool(all));
        for (int s = 0; s <= count; s++) {
          String seed = s == count ? "all" : "" + (s + (count > 1 ? 1 : 0));
          if (s < count && count == 1) continue;
          for (Shell q : all.get(s)) shells.printf("%s,%s,%.6f,%d,%.9e,%.9e,%.3e,%.6e,%.6e%n", key, seed, q.r, q.n, q.plain, q.even, q.se, q.total, q.smooth);
          if (key.contains("control")) {
            if (s == count) {
              double big = 0;
              for (Shell q : all.get(s).subList((int) FIT_FROM, to)) big = Math.max(big, Math.max(Math.abs(q.plain), q.total));
              log("%s: control, largest shell mean or scatter in the window %.1e", key, big);
            }
            continue;
          }
          for (boolean even : new boolean[]{false, true}) {
            double[][] every = s == count ? new double[P_COUNT][] : null;
            Fit f = fit(all.get(s), (int) FIT_FROM, to, q -> even ? q.even : q.plain, u, every);
            String avg = even ? "balanced" : "plain";
            fits.printf("%s,%s,%s,%.2f,%.2f,%.2f,%.5e,%.5e,%.3f,%b,%b%n", key, seed, avg, f.p, f.low, f.high, f.a, f.c, f.misfit, f.found, f.edge());
            if (every != null) {
              log("%s %s: %s", key, avg, f.text());
              for (double[] e : every) if (Math.abs(e[0] * 20 - Math.rint(e[0] * 20)) < 1e-6)
                scan.printf("%s,%s,%.2f,%.5e,%.5e,%.2e,%.3f%n", key, avg, e[0], e[1], e[2], e[3], e[4]);
            }
          }
          for (boolean smooth : new boolean[]{false, true}) {
            double[] q = slope(all.get(s), (int) FIT_FROM, to, z -> smooth ? z.smooth : z.total);
            String what = smooth ? "direction smooth" : "direction total";
            fits.printf("%s,%s,%s,%.3f,%.3f,%.3f,0,%.5e,,true,false%n", key, seed, what, q[0], q[0] - q[1], q[0] + q[1], q[2]);
            if (s == count) log("%s %s: p=%.2f +- %.2f, c=%.3e", key, what, q[0], q[1], q[2]);
          }
        }
      }
    }
  }
}
