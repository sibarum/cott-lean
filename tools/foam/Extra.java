import java.io.*;
import java.nio.file.*;
import java.util.*;

/**
 * Exploratory checks, thought of AFTER the results were seen. Unlike FoamDefect, this names 1/r on purpose, to bound it.
 * 1. Shell mean of the density change times box^3, against r / box. If the boxes agree, it comes from the wall.
 * 2. A shell-mean density of k/r means an outward displacement of -k/2 at every r (what a shell loses has crossed its
 *    faces). So fit outward = a r + b r^-2 + const and read k = -2 const, for each seed. Spread over seeds gives the error.
 * Run with FoamDefect on the class path: java -cp ... Extra tools/foam/results
 */
public class Extra {
  public static void main(String[] args) throws Exception {
    Locale.setDefault(Locale.ROOT);
    Map<String, List<List<FoamDefect.Shell>>> all = new TreeMap<>();
    try (var list = Files.list(Path.of(args[0], "raw"))) {
      for (Path p : list.sorted().toList()) try (var in = new ObjectInputStream(new BufferedInputStream(Files.newInputStream(p)))) {
        @SuppressWarnings("unchecked") var part = (Map<String, List<List<FoamDefect.Shell>>>) in.readObject();
        part.forEach((k, v) -> all.computeIfAbsent(k, q -> new ArrayList<>()).addAll(v));
      }
    }
    String[] kinds = {"oversized", "extra", "missing"};
    int[] sizes = {40, 60, 80, 100};
    System.out.println("1. FCC, balanced shell mean of density x box^3, by r / box (columns: box 40 60 80 100)");
    for (String k : kinds) for (double x : new double[]{0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45}) {
      StringBuilder s = new StringBuilder(String.format("%-10s %.2f", k, x));
      for (int size : sizes) {
        var sh = all.get("A fcc|" + k + "|density|" + size).get(0);
        double sum = 0;   // two shells either side
        int at = (int) Math.round(x * size), m = 0;
        for (int i = at - 1; i <= at; i++) if (i < sh.size()) { sum += sh.get(i).even; m++; }
        s.append(String.format(" %9.3f", sum / m * size * size * size));
      }
      System.out.println(s);
    }
    System.out.println("2. k in density = k/r from the displacement; for glass mean over seeds +- 95% (t, 4 degrees), then each seed");
    for (String m : new String[]{"fcc", "glass"}) for (String k : kinds) for (int size : sizes) {
      List<Double> v = new ArrayList<>();
      double push = 0;
      for (var sh : all.get("A " + m + "|" + k + "|outward|" + size)) {
        double[][] a = new double[3][4];
        for (int i = 4; i < size / 4; i++) {
          var s = sh.get(i);
          double[] row = {s.r, s.pow[180], 1};     // pow[180] is the mean of r^-2
          double w = s.n;
          for (int p = 0; p < 3; p++) { for (int q = 0; q < 3; q++) a[p][q] += w * row[p] * row[q]; a[p][3] += w * row[p] * s.even; }
        }
        double[] c = FoamDefect.solve(a);
        v.add(-2 * c[2]); push += c[1];
      }
      double mean = v.stream().mapToDouble(d -> d).average().orElse(0), var = 0;
      for (double d : v) var += (d - mean) * (d - mean);
      String err = v.size() > 1 ? String.format("+- %.1e", 2.776 * Math.sqrt(var / (v.size() - 1) / v.size())) : "";
      System.out.printf("%-5s %-9s %3d: k = %9.2e %s   (outward b = %.2e) %s%n", m, k, size, mean, err, push / v.size(),
          v.size() > 1 ? v.stream().map(d -> String.format("%.1e", d)).toList() : "");
    }
  }
}
