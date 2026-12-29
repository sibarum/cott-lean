import java.nio.file.*;
import java.util.*;

/** Draws the log-log plots from shells.csv and fits.csv. Run: java tools/foam/Plots.java tools/foam/results */
public class Plots {
  static final String INK = "#191919", GREY = "#666666", GRID = "#e6e6e6", BLUE = "#257de0", ORANGE = "#f47230", AQUA = "#00b894";
  static final int W = 330, H = 270, LEFT = 62, TOP = 86, GAP = 34, ROW = 62;
  static List<String[]> shells, fits;
  static StringBuilder out;

  record Series(String name, String color, List<double[]> points, double[] line) {}   // points {r, value}; line {c, p}

  static List<double[]> shell(String medium, String kind, String what, int size, int column) {
    List<double[]> p = new ArrayList<>();
    for (String[] s : shells) if (s[0].equals(medium) && s[1].equals(kind) && s[2].equals(what) && s[3].equals("" + size) && s[4].equals("all")) {
      double r = Double.parseDouble(s[5]), v = Double.parseDouble(s[column]);
      if (r >= 2 && r <= size / 2.0 - 1 && !Double.isNaN(v)) p.add(new double[]{r, v});
    }
    return p;
  }
  static String[] fit(String medium, String kind, String what, int size, String average) {
    for (String[] s : fits) if (s[0].equals(medium) && s[1].equals(kind) && s[2].equals(what) && s[3].equals("" + size) && s[4].equals("all") && s[5].equals(average)) return s;
    throw new IllegalArgumentException(medium + kind + what + size + average);
  }
  static double num(String s) { return Double.parseDouble(s); }

  static void text(double x, double y, String s, int size, String color, String more) {
    out.append(String.format("<text x='%.1f' y='%.1f' font-size='%d' fill='%s' %s>%s</text>%n", x, y, size, color, more, s));
  }
  static void begin(int cols, int rows, String title, String sub, Object[][] legend) {
    int w = LEFT + cols * (W + GAP) + 10, h = TOP + rows * (H + ROW) + 6;
    out = new StringBuilder(String.format("<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 %d %d' width='%d' height='%d' font-family='system-ui, Segoe UI, sans-serif'>%n<rect width='100%%' height='100%%' fill='#ffffff'/>%n", w, h, w, h));
    text(16, 24, title, 17, INK, "font-weight='600'");
    text(16, 43, sub, 12, GREY, "");
    double x = 22;
    for (Object[] l : legend) {
      out.append(String.format("<circle cx='%.1f' cy='58' r='4' fill='%s' stroke='%s' stroke-width='1.6'/>%n", x, l.length > 2 ? "#ffffff" : l[1], l[1]));
      text(x + 9, 62, (String) l[0], 12, INK, "");
      x += 28 + 6.3 * ((String) l[0]).length();
    }
  }
  /** Filled where the value is above zero, hollow where below. */
  static void panel(int col, int row, String title, String note, double[] xs, double[] ys, double fitTo, String yName, List<Series> series) {
    double x0 = LEFT + col * (W + GAP), y0 = TOP + 18 + row * (H + ROW);
    double lx0 = Math.log10(xs[0]), lx1 = Math.log10(xs[1]), ly0 = Math.log10(ys[0]), ly1 = Math.log10(ys[1]);
    java.util.function.DoubleUnaryOperator X = r -> x0 + W * (Math.log10(r) - lx0) / (lx1 - lx0), Y = v -> y0 + H * (ly1 - Math.log10(v)) / (ly1 - ly0);
    text(x0, y0 - 6, title, 13, INK, "font-weight='600'");
    out.append(String.format("<rect x='%.1f' y='%.1f' width='%.1f' height='%d' fill='#f4f4f4'/>%n", X.applyAsDouble(4), y0, X.applyAsDouble(fitTo) - X.applyAsDouble(4), H));
    for (int d = (int) Math.ceil(ly0); d <= ly1 + 1e-9; d++) {
      double y = Y.applyAsDouble(Math.pow(10, d));
      out.append(String.format("<line x1='%.1f' x2='%.1f' y1='%.1f' y2='%.1f' stroke='%s'/>%n", x0, x0 + W, y, y, GRID));
      text(x0 - 5, y + 4, "10<tspan dy='-4' font-size='8'>" + d + "</tspan>", 11, GREY, "text-anchor='end'");
    }
    for (int r : new int[]{2, 3, 5, 10, 20, 30, 50}) if (r >= xs[0] && r <= xs[1]) text(X.applyAsDouble(r), y0 + H + 14, "" + r, 11, GREY, "text-anchor='middle'");
    text(x0 + W / 2.0, y0 + H + 29, "distance from the defect, r (spacings)", 11, GREY, "text-anchor='middle'");
    if (col == 0) text(x0 - 44, y0 + H / 2.0, yName, 11, GREY, String.format("text-anchor='middle' transform='rotate(-90 %.1f %.1f)'", x0 - 44, y0 + H / 2.0));
    for (Series s : series) {
      if (s.line != null) {
        double a = 4, b = fitTo, va = Math.abs(s.line[0]) * Math.pow(a, -s.line[1]), vb = Math.abs(s.line[0]) * Math.pow(b, -s.line[1]);
        out.append(String.format("<line x1='%.1f' y1='%.1f' x2='%.1f' y2='%.1f' stroke='%s' stroke-width='2'/>%n", X.applyAsDouble(a), Y.applyAsDouble(va), X.applyAsDouble(b), Y.applyAsDouble(vb), s.color));
      }
      for (double[] p : s.points) {
        double v = Math.abs(p[1]);
        if (v < ys[0] || v > ys[1] || p[0] > xs[1] || p[0] < xs[0]) continue;
        out.append(String.format("<circle cx='%.1f' cy='%.1f' r='3' fill='%s' stroke='%s' stroke-width='1.3'/>%n", X.applyAsDouble(p[0]), Y.applyAsDouble(v), p[1] > 0 ? s.color : "#ffffff", s.color));
      }
    }
    String[] lines = note.split("\\|");
    for (int i = 0; i < lines.length; i++) text(x0 + W - 8, y0 + 17 + 15 * i, lines[i], 11, INK, "text-anchor='end'");
  }
  static void end(Path file) throws Exception { Files.writeString(file, out.append("</svg>\n")); }

  static String power(String[] f) {
    return f[12].equals("false") ? "no falloff detected" : f[13].equals("true") ? "undetermined" : String.format("p = %s [%s, %s]", f[6], f[7], f[8]);
  }

  public static void main(String[] args) throws Exception {
    Locale.setDefault(Locale.ROOT);
    Path dir = Path.of(args[0]);
    shells = Files.readAllLines(dir.resolve("shells.csv")).stream().skip(1).map(l -> l.split(",")).toList();
    fits = Files.readAllLines(dir.resolve("fits.csv")).stream().skip(1).map(l -> l.split(",")).toList();
    int big = fits.stream().mapToInt(f -> Integer.parseInt(f[3])).max().getAsInt();
    double to = big / 4.0;
    String[] kinds = {"oversized", "extra", "missing"}, media = {"fcc", "glass"};
    String box = "Box " + big + " spacings across. Grey: the range fitted. Filled: above zero. Hollow: below zero. ";

    begin(3, 2, "Model A: change in local density around one defect", box + "Glass is the mean of 5 seeds.",
        new Object[][]{{"shell mean, all directions", BLUE}, {"spread within the shell (direction and disorder), with its fit", ORANGE}});
    for (int m = 0; m < 2; m++) for (int k = 0; k < 3; k++) {
      String[] f = fit("A " + media[m], kinds[k], "density", big, "plain"), g = fit("A " + media[m], kinds[k], "density", big, "direction total");
      panel(k, m, media[m].toUpperCase() + ", " + kinds[k] + " bubble", "mean: " + power(f) + "|" + String.format("spread: p = %.2f", num(g[6])),
          new double[]{2, 50}, new double[]{1e-9, 1}, to, "size of the density change", List.of(
              new Series("mean", BLUE, shell("A " + media[m], kinds[k], "density", big, 7), null),
              new Series("spread", ORANGE, shell("A " + media[m], kinds[k], "density", big, 10), new double[]{num(g[10]), num(g[6])})));
    }
    end(dir.resolve("density.svg"));

    String[] tint = {BLUE, ORANGE, AQUA};
    begin(2, 1, "Model A: outward displacement, shell mean", box + "The wall's uniform squeeze (a r) is taken off.",
        new Object[][]{{"oversized", BLUE}, {"extra", ORANGE}, {"missing", AQUA}});
    for (int m = 0; m < 2; m++) {
      List<Series> all = new ArrayList<>();
      String note = "";
      for (int k = 0; k < 3; k++) {
        String[] f = fit("A " + media[m], kinds[k], "outward", big, "plain");
        List<double[]> p = shell("A " + media[m], kinds[k], "outward", big, 7);
        for (double[] q : p) q[1] -= num(f[9]) * q[0];
        all.add(new Series(kinds[k], tint[k], p, f[12].equals("true") ? new double[]{num(f[10]), num(f[6])} : null));
        note += kinds[k] + ": " + power(f) + "|";
      }
      panel(m, 0, media[m].toUpperCase(), note, new double[]{2, 50}, new double[]{1e-7, 1}, to, "size of the displacement", all);
    }
    end(dir.resolve("displacement.svg"));

    int[] sizes = {40, 60, big};
    begin(2, 1, "Model B: height around a debt of 1", "The boundary constant is taken off each. Grey: the range fitted in the largest box. Hollow: below zero, so lower near the debt.",
        new Object[][]{{"box 40", BLUE}, {"box 60", ORANGE}, {"box " + big, AQUA}});
    for (int m = 0; m < 2; m++) {
      List<Series> all = new ArrayList<>();
      String note = "";
      for (int k = 0; k < 3; k++) {
        String[] f = fit("B " + media[m], "debt", "height", sizes[k], "plain");
        List<double[]> p = shell("B " + media[m], "debt", "height", sizes[k], 7);
        for (double[] q : p) q[1] -= num(f[9]);
        all.add(new Series("", tint[k], p, k == 2 ? new double[]{num(f[10]), num(f[6])} : null));
        note += "box " + sizes[k] + ": " + power(f) + "|";
      }
      panel(m, 0, media[m].toUpperCase(), note, new double[]{2, 50}, new double[]{1e-4, 1e-1}, to, "size of the height", all);
    }
    end(dir.resolve("height.svg"));
  }
}
