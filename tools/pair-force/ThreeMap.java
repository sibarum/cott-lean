import java.io.*;
import java.util.*;
import java.util.stream.*;

/**
 * Where the field is around three still quarks: three lines that meet, or three separate pulls?
 * Run: java -Xmx12g ThreeMap.java run | check        Writes three-map.csv.
 *
 * The quarks stand at (a,0,0), (0,a,0) and (0,0,a), all sides equal. In their plane the nodes make a grid of triangles. For a = 3 the middle (1,1,1) is a node.
 * Beside each picture of the three, the three pairs are measured at the same places, one pair at a time with the third quark away. Half of their sum is what separate pulls would give.
 * That is exact where turns are weak. So: joint = field of the three - half of the sum of the pairs.
 * The field is the gain of the squares along time, times b. It was the sure part for two quarks. Loops are as in ThreeLines: paths averaged, links in time calmed, which is right for every node of the plane but the quarks.
 *
 * Expected, written before the first run:
 *  1. check, at b = 20 where turns are weak: nothing is left over, in the middle or on the sides.
 *  2. At b = 5.7 and a = 3, 0.76 fm to a side: more in the middle than the pairs give, and less on the sides. By the energies the joint was at 0.3 of its full strength there, so not by much.
 *  3. More so at a = 4, 1.02 fm, where the energies gave about 0.5. But it may be lost in noise.
 *  4. The same from loops 2 and 3 ticks long.
 *  Added after a small first run: at b = 20 a little was left over in the middle after all, less so for longer loops. The lines of the three start joined in the middle, which may plant a joint there.
 *  So they are also started joined at the corner (0,0,0), which is off the plane of the quarks. A real joint is in the middle from either start.
 *  What would sink a joint: nothing left over in the middle, or less than nothing.
 */
public class ThreeMap {
    static final int L = 12, S = L * L * L, M = 18; static final int[] AS = {3, 4}, TS = {2, 3}; static final int[][][] MID = {{{0, 1}, {1}}, {{1}, {1, 2}}}; // ticks for squares along time, and in space
    /** [a][ticks][three, pairs, or three that start joined at the corner][along time or in space][place from the corner of the axes] */
    static final class Tally { final double[][][][][] m = new double[2][2][3][2][S]; final double[][][] w = new double[2][2][3]; final double[] p = new double[2]; int n; }
    static Tally chain(double b, long seed, int warm, int count, int smooth) {
        TripleForce f = new TripleForce(L, L, b, seed); f.sweeps(warm); Tally y = new Tally(); int V = f.sites, T = L; double[] co = new double[L], si = new double[L]; for (int i = 0; i < L; i++) { co[i] = Math.cos(2 * Math.PI * i / L); si[i] = Math.sin(2 * Math.PI * i / L); }
        double[] t = new double[M], c = new double[M]; double[][] w = new double[3][M], post = new double[4][M * V]; int[][] pl = {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}};
        for (int n = 0; n < count; n++) { f.sweeps(1); double[][] sum = new double[2][V];
            for (int[] q : pl) { int d = q[0], e = q[1]; double[] sq = new double[V]; double all = 0; for (int s = 0; s < V; s++) { TripleForce.one(t); TripleForce.mul(t, f.u, TripleForce.at(s, d), false); TripleForce.mul(t, f.u, TripleForce.at(f.up[d][s], e), false); TripleForce.mul(t, f.u, TripleForce.at(f.up[e][s], d), true); TripleForce.mul(t, f.u, TripleForce.at(s, e), true); all += sq[s] = TripleForce.trace(t); }
                int k = e == 3 ? 0 : 1; y.p[k] += all / V; for (int s = 0; s < V; s++) { int a = f.down[d][s]; sum[k][s] += k == 0 ? (sq[s] + sq[a]) / 2 : (sq[s] + sq[a] + sq[f.down[e][s]] + sq[f.down[e][a]]) / 4; } }
            double[][][] cr = new double[2][T][S], ci = new double[2][T][S]; for (int k = 0; k < 2; k++) for (int z = 0; z < T; z++) { System.arraycopy(sum[k], z * S, cr[k][z], 0, S); EnergyMap.wave(cr[k][z], ci[k][z], L, co, si, 1); }
            double[] v = ThreeLines.still(f, f.smooth(smooth)); f.run(v, 3, 3, post);
            for (int ai = 0; ai < 2; ai++) for (int[] turn : ThreeLines.TURNS) { int a = AS[ai]; int[][] at = new int[3][3]; double[][][] W = new double[3][2][V]; for (int in = 1; in >= 0; in--) { double[][] p = new double[3][]; int[][] end = new int[3][]; for (int e = 0; e < 3; e++) { int[] st = new int[3]; for (int d = 0; d < 3; d++) { st[d] = turn[d] * ((d == e ? a : 0) - in); at[e][d] = turn[d] * (d == e ? a : 0); } p[e] = ThreeLines.path(f, v, st); end[e] = ThreeLines.ends(f, st); }
                int[] corner = ThreeLines.ends(f, new int[]{-turn[0] * in, -turn[1] * in, -turn[2] * in});
                for (int s = 0; s < V; s++) for (int ti = 0; ti < 2; ti++) { int z = s; for (int i = 0; i < TS[ti]; i++) z = f.up[3][z]; for (int e = 0; e < 3; e++) { System.arraycopy(p[e], M * s, w[e], 0, M); TripleForce.mul(w[e], post[TS[ti]], M * end[e][s], false); TripleForce.mul(w[e], p[e], M * z, true); } ThreeEnds.cross(w[1], w[2], c); W[in == 1 ? 0 : 2][ti][corner[s]] += ThreeEnds.three(w[0], c); } }
                for (int e = 0; e < 3; e++) { int g = (e + 1) % 3; int[] st = new int[3]; for (int d = 0; d < 3; d++) st[d] = at[g][d] - at[e][d]; double[] q = ThreeLines.path(f, v, st); int[] to = ThreeLines.ends(f, st), back = ThreeLines.ends(f, new int[]{-at[e][0], -at[e][1], -at[e][2]});
                    for (int s = 0; s < V; s++) for (int ti = 0; ti < 2; ti++) { int z = s; for (int i = 0; i < TS[ti]; i++) z = f.up[3][z]; System.arraycopy(q, M * s, t, 0, M); TripleForce.mul(t, post[TS[ti]], M * to[s], false); TripleForce.mul(t, q, M * z, true); TripleForce.mul(t, post[TS[ti]], M * s, true); W[1][ti][back[s]] += TripleForce.trace(t) / 3; } }
                for (int k = 0; k < 3; k++) for (int ti = 0; ti < 2; ti++) { double o = 0; for (double x : W[k][ti]) o += x; y.w[ai][ti][k] += o / V / 4; double[][] ar = new double[2][S], am = new double[2][S];
                    for (int z = 0; z < T; z++) { double[] wr = Arrays.copyOfRange(W[k][ti], z * S, z * S + S), wi = new double[S]; EnergyMap.wave(wr, wi, L, co, si, 1); for (int q = 0; q < 2; q++) for (int m : MID[ti][q]) { double[] u = cr[q][(z + m) % T], h = ci[q][(z + m) % T]; double g = 1.0 / MID[ti][q].length; for (int x = 0; x < S; x++) { ar[q][x] += g * (wr[x] * u[x] + wi[x] * h[x]); am[q][x] += g * (wr[x] * h[x] - wi[x] * u[x]); } } }
                    for (int q = 0; q < 2; q++) { EnergyMap.wave(ar[q], am[q], L, co, si, -1); for (int x = 0; x < S; x++) { int i = Math.floorMod(turn[0] * (x % L), L), j = Math.floorMod(turn[1] * (x / L % L), L), h = Math.floorMod(turn[2] * (x / (L * L)), L); y.m[ai][ti][k][q][x] += ar[q][(h * L + j) * L + i] / ((double) S * S * T) / 4; } } } }
            y.n++; }
        return y;
    }
    /** b x gain at every place. what: 0 the three, 1 half the sum of the pairs, 2 what is left over, 3 the same for the start at the corner, 4 the three from that start. part: 0 along time, 1 all energy. Same for every order of the axes. */
    static double[] map(List<Tally> l, int ai, int ti, int what, int part, double b) { double[] o = new double[S]; double pt = 0, ps = 0, n = 0; double[] w = new double[3]; for (Tally t : l) { n += t.n; pt += t.p[0]; ps += t.p[1]; w[0] += t.w[ai][ti][0]; w[1] += t.w[ai][ti][1]; w[2] += t.w[ai][ti][2]; }
        for (int k = 0; k < 3; k++) { double sign = k == 1 ? (what == 1 ? 1.5 : what == 2 || what == 3 ? -1.5 : 0) : k == 0 ? (what == 0 || what == 2 ? 1 : 0) : (what == 3 || what == 4 ? 1 : 0); if (sign == 0) continue; for (int q = 0; q <= part; q++) { double g = b * sign * (q == 0 ? 1 : -1), mean = (q == 0 ? pt : ps) / n; for (int x = 0; x < S; x++) { double s = 0; for (Tally t : l) s += t.m[ai][ti][k][q][x]; o[x] += g * (s / w[k] - mean); } } }
        double[] r = new double[S]; int[][] per = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}, {0, 2, 1}, {2, 1, 0}, {1, 0, 2}}; for (int x = 0; x < S; x++) { int[] c = {x % L, x / L % L, x / (L * L)}; for (int[] q : per) r[x] += o[(c[q[2]] * L + c[q[1]]) * L + c[q[0]]] / 6; } return r; }
    static int at(int x, int y, int z) { return (Math.floorMod(z, L) * L + Math.floorMod(y, L)) * L + Math.floorMod(x, L); }
    interface Of { double of(List<Tally> l); }
    static double[] jack(List<Tally> l, Of f) { double a = f.of(l), v = 0; int n = l.size(); for (int i = 0; i < n; i++) { List<Tally> m = new ArrayList<>(l); m.remove(i); double d = f.of(m) - a; v += d * d; } return new double[]{a, Math.sqrt(v * (n - 1) / n)}; }
    public static void main(String[] z) throws IOException {
        long t0 = System.nanoTime(); boolean check = z[0].equals("check"); double b = check ? 20 : 5.7; int jobs = 15, count = z.length > 1 ? Integer.parseInt(z[1]) : check ? 8 : 60;
        List<Tally> l = IntStream.range(0, jobs).parallel().mapToObj(i -> chain(b, (check ? 91000 : 92000) + i, check ? 60 : 80, count, 10)).toList(); System.out.printf("b = %.1f, 12^4, %d pictures, 4 triangles in each. Field x b: the three, half the sum of the pairs, what is left over, and the same when the lines start joined at the corner%n", b, jobs * count);
        int[][][] spots = {{{1, 1, 1}, {2, 1, 0}}, {{2, 1, 1}, {2, 2, 0}, {3, 1, 0}}}; String[][] names = {{"the middle", "on a side, a third along"}, {"next to the middle", "on a side, half way", "on a side, a quarter along"}};
        for (int ai = 0; ai < 2; ai++) for (int ti = 0; ti < 2; ti++) { int A = ai, t = ti; System.out.printf("%n a = %d, loops %d ticks long. Size of the loops: three %.5f, pairs %.5f%n", AS[ai], TS[ti], l.stream().mapToDouble(x -> x.w[A][t][0]).sum() / jobs / count, l.stream().mapToDouble(x -> x.w[A][t][1]).sum() / jobs / count);
            for (int part = 0; part < 2; part++) for (int i = 0; i < spots[ai].length; i++) { int P = part; int[] s = spots[ai][i]; StringBuilder o = new StringBuilder(String.format("  %-10s %-27s", part == 0 ? "field" : "all energy", names[ai][i])); for (int what = 0; what < 4; what++) { int q = what; double[] v = jack(l, m -> map(m, A, t, q, P, b)[at(s[0], s[1], s[2])]); o.append(String.format("  %8.5f +- %.5f", v[0], v[1])); } System.out.println(o); } }
        if (!check) { PrintWriter out = new PrintWriter("three-map.csv"); out.println("a,ticks,x,y,z,three,pairs,error,corner"); for (int ai = 0; ai < 2; ai++) for (int ti = 0; ti < 2; ti++) { int A = ai, t = ti; double[] u = map(l, ai, ti, 0, 0, b), p = map(l, ai, ti, 1, 0, b), cc = map(l, ai, ti, 4, 0, b); double[][] k = new double[jobs][]; for (int i = 0; i < jobs; i++) { List<Tally> m = new ArrayList<>(l); m.remove(i); k[i] = map(m, A, t, 2, 0, b); }
            for (int x = -4; x <= 7; x++) for (int y = -4; y <= 7; y++) { int q = AS[ai] - x - y; if (q < -4 || q > 7) continue; int s = at(x, y, q); double v = 0; for (double[] e : k) v += Math.pow(e[s] - u[s] + p[s], 2); out.printf("%d,%d,%d,%d,%d,%.6f,%.6f,%.6f,%.6f%n", AS[ai], TS[ti], x, y, q, u[s], p[s], Math.sqrt(v * (jobs - 1) / jobs), cc[s]); } } out.close(); }
        System.out.printf("%n%.0f s%n", (System.nanoTime() - t0) / 1e9);
    }
}
