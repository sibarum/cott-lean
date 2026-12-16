package cliffordmachine;

/**
 * The naive simulator of Hilbert.lean over the Gaussian integers, as Integral.lean has it: all {@code 2ⁿ} amplitudes,
 * and {@code H} without its {@code 1/√2}. It knows nothing of Paulis. The amplitudes are halved together while all of
 * them are even, which changes no outcome and keeps them small.
 */
final class StateVector {
    private final long[] re, im;

    StateVector(int n) {
        re = new long[1 << n];
        im = new long[1 << n];
        re[0] = 1;
    }

    void gate(int code, int a, int b) {
        int p = 1 << a, q = 1 << b;
        for (int s = 0; s < re.length; s++) {
            boolean one = (s & p) != 0, other = (s & q) != 0;
            switch (code) {
                case Circuit.H -> {
                    if (!one) {
                        long u = re[s], v = im[s], x = re[s | p], y = im[s | p];
                        re[s] = u + x; im[s] = v + y; re[s | p] = u - x; im[s | p] = v - y;
                    }
                }
                case Circuit.S -> { if (one) { long t = re[s]; re[s] = -im[s]; im[s] = t; } }
                case Circuit.X -> { if (!one) swap(s, s | p); }
                case Circuit.Y -> {
                    if (!one) {
                        // |0⟩ → i|1⟩, |1⟩ → −i|0⟩
                        long u = re[s], v = im[s], x = re[s | p], y = im[s | p];
                        re[s] = y; im[s] = -x; re[s | p] = -v; im[s | p] = u;
                    }
                }
                case Circuit.Z -> { if (one) negate(s); }
                case Circuit.CZ -> { if (one && other) negate(s); }
                case Circuit.CNOT -> { if (one && !other) swap(s, s | q); }
                default -> throw new AssertionError();
            }
        }
        if (code == Circuit.H) {
            while (allEven()) {
                for (int s = 0; s < re.length; s++) { re[s] /= 2; im[s] /= 2; }
            }
        }
    }

    private boolean allEven() {
        long any = 0;
        for (int s = 0; s < re.length; s++) any |= re[s] | im[s];
        if (any == 0) throw new AssertionError("the zero vector");
        return (any & 1) == 0;
    }

    /** The squared lengths of the part with qubit {@code a} at 0 and the part with it at 1. */
    long[] split(int a) {
        long[] w = new long[2];
        for (int s = 0; s < re.length; s++) w[s >> a & 1] += re[s] * re[s] + im[s] * im[s];
        return w;
    }

    void collapse(int a, int outcome) {
        for (int s = 0; s < re.length; s++) if ((s >> a & 1) != outcome) { re[s] = 0; im[s] = 0; }
    }

    private void swap(int s, int t) {
        long u = re[s], v = im[s];
        re[s] = re[t]; im[s] = im[t]; re[t] = u; im[t] = v;
    }

    private void negate(int s) { re[s] = -re[s]; im[s] = -im[s]; }
}
