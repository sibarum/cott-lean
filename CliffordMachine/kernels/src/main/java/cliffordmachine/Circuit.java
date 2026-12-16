package cliffordmachine;

import java.util.Arrays;

/**
 * A list of gates and {@code Z} measurements on {@code n} qubits: {@code Op} in Tableau.lean.
 *
 * <p>An operation is three ints: its code and two qubits. {@code CNOT} and {@code CZ} need two different qubits, as
 * their types in Lean do.
 */
public final class Circuit {

    public static final int H = 0, S = 1, X = 2, Y = 3, Z = 4, CZ = 5, CNOT = 6, MEASURE = 7;

    public final int qubits;
    private int[] ops = new int[96];
    private int size;
    private int measurements;

    public Circuit(int qubits) {
        if (qubits < 1) {
            throw new IllegalArgumentException("at least one qubit, got " + qubits);
        }
        this.qubits = qubits;
    }

    public Circuit h(int a) { return add(H, a, 0); }
    public Circuit s(int a) { return add(S, a, 0); }
    public Circuit x(int a) { return add(X, a, 0); }
    public Circuit y(int a) { return add(Y, a, 0); }
    public Circuit z(int a) { return add(Z, a, 0); }
    public Circuit cz(int a, int b) { return add(CZ, a, b); }
    /** Control {@code a}, target {@code b}. */
    public Circuit cnot(int a, int b) { return add(CNOT, a, b); }
    public Circuit measure(int a) { return add(MEASURE, a, 0); }

    public Circuit add(int code, int a, int b) {
        if (code < H || code > MEASURE) {
            throw new IllegalArgumentException("no operation " + code);
        }
        if (a < 0 || a >= qubits || b < 0 || b >= qubits) {
            throw new IllegalArgumentException("qubits " + a + ", " + b + " of " + qubits);
        }
        if ((code == CZ || code == CNOT) && a == b) {
            throw new IllegalArgumentException("a two-qubit gate on qubit " + a + " twice");
        }
        if (3 * size == ops.length) {
            ops = Arrays.copyOf(ops, 2 * ops.length);
        }
        ops[3 * size] = code;
        ops[3 * size + 1] = a;
        ops[3 * size + 2] = b;
        size++;
        if (code == MEASURE) {
            measurements++;
        }
        return this;
    }

    public int size() { return size; }
    public int measurements() { return measurements; }
    public int code(int k) { return ops[3 * k]; }
    public int a(int k) { return ops[3 * k + 1]; }
    public int b(int k) { return ops[3 * k + 2]; }
}
