package cliffordmachine;

import java.util.BitSet;

/**
 * The specification of Tableau.lean written row by row, one boolean per bit and every total counted in full: slow, and
 * sharing no code and no layout with the kernels.
 */
final class Reference {
    final int n;
    final boolean[][] x, z;
    final boolean[] r;
    final BitSet bits = new BitSet(), random = new BitSet();
    private int measured;

    Reference(int n) {
        this.n = n;
        x = new boolean[2 * n][n];
        z = new boolean[2 * n][n];
        r = new boolean[2 * n];
        for (int i = 0; i < n; i++) {
            x[i][i] = true;
            z[n + i][i] = true;
        }
    }

    /** The exponent of i in the product of two Paulis, from their case table. */
    private static int g(boolean x1, boolean z1, boolean x2, boolean z2) {
        int a = x2 ? 1 : 0, b = z2 ? 1 : 0;
        if (x1 && z1) return b - a;
        if (x1) return b * (2 * a - 1);
        if (z1) return a * (1 - 2 * b);
        return 0;
    }

    /** {@code coins} is indexed from this run's first measurement, {@link #bits} and {@link #random} from the first ever. */
    void run(Circuit c, BitSet coins) {
        int first = measured;
        for (int k = 0; k < c.size(); k++) {
            int a = c.a(k), b = c.b(k);
            if (c.code(k) == Circuit.MEASURE) {
                measure(a, coins.get(measured - first));
                continue;
            }
            for (int i = 0; i < 2 * n; i++) {
                boolean[] u = x[i], w = z[i];
                switch (c.code(k)) {
                    case Circuit.H -> { r[i] ^= u[a] & w[a]; boolean t = u[a]; u[a] = w[a]; w[a] = t; }
                    case Circuit.S -> { r[i] ^= u[a] & w[a]; w[a] ^= u[a]; }
                    case Circuit.X -> r[i] ^= w[a];
                    case Circuit.Y -> r[i] ^= u[a] ^ w[a];
                    case Circuit.Z -> r[i] ^= u[a];
                    case Circuit.CZ -> { r[i] ^= u[a] & u[b] & (w[a] ^ w[b]); w[a] ^= u[b]; w[b] ^= u[a]; }
                    case Circuit.CNOT -> { r[i] ^= u[a] & w[b] & (u[b] == w[a]); u[b] ^= u[a]; w[a] ^= w[b]; }
                    default -> throw new AssertionError();
                }
            }
        }
    }

    private void measure(int a, boolean coin) {
        int p = n;
        while (p < 2 * n && !x[p][a]) p++;
        if (p < 2 * n) {
            for (int i = 0; i < 2 * n; i++) {
                if (i != p && x[i][a]) r[i] = multiply(x[p], z[p], r[p], x[i], z[i], r[i]);
            }
            x[p - n] = x[p];
            z[p - n] = z[p];
            r[p - n] = r[p];
            x[p] = new boolean[n];
            z[p] = new boolean[n];
            z[p][a] = true;
            r[p] = coin;
            bits.set(measured, coin);
            random.set(measured);
        } else {
            boolean[] sx = new boolean[n], sz = new boolean[n];
            boolean sr = false;
            for (int i = 0; i < n; i++) {
                if (x[i][a]) sr = multiply(x[n + i], z[n + i], r[n + i], sx, sz, sr);
            }
            bits.set(measured, sr);
        }
        measured++;
    }

    /** rowsum: the second row becomes the first times it; its new sign is returned. */
    private boolean multiply(boolean[] ux, boolean[] uz, boolean ur, boolean[] vx, boolean[] vz, boolean vr) {
        int total = (ur ? 2 : 0) + (vr ? 2 : 0);
        for (int j = 0; j < n; j++) {
            total += g(ux[j], uz[j], vx[j], vz[j]);
            vx[j] ^= ux[j];
            vz[j] ^= uz[j];
        }
        return (Math.floorMod(total, 4) & 2) != 0;
    }
}
