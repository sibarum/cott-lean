package cliffordmachine;

import dev.supirvast.vastir.tools.Accelerator;

import java.util.BitSet;
import java.util.Random;

/**
 * Times the kernels on the GPU, upload and readback included: {@code Timing 1000 10000}, the numbers of qubits. Not a
 * test, and not a comparison with another simulator.
 */
final class Timing {

    private static final int GATES = 1 << 18, MEASURED = 1024;

    public static void main(String[] args) {
        try (Accelerator accelerator = new Accelerator()) {
            System.out.printf("%8s %14s %22s %22s%n", "qubits", "gates/s", "random, µs each", "determined, µs each");
            for (String arg : args) {
                int n = Integer.parseInt(arg);
                Random rnd = new Random(1);
                Circuit gates = new Circuit(n);
                for (int k = 0; k < GATES; k++) {
                    int a = rnd.nextInt(n), code = new int[] {Circuit.H, Circuit.S, Circuit.CNOT}[rnd.nextInt(3)];
                    gates.add(code, a, code == Circuit.CNOT ? (a + 1 + rnd.nextInt(n - 1)) % n : 0);
                }
                Circuit measure = new Circuit(n);
                int count = Math.min(n, MEASURED);
                for (int a = 0; a < count; a++) {
                    measure.measure(a);
                }
                try (CliffordMachine machine = CliffordMachine.gpu(accelerator, n)) {
                    machine.run(gates, new BitSet());   // warm up, and leave the tableau dense
                    machine.run(new Circuit(n).h(0).measure(0), new BitSet());
                    long t0 = System.nanoTime();
                    machine.run(gates, new BitSet());
                    machine.finish();
                    long t1 = System.nanoTime();
                    int open = machine.run(measure, new BitSet()).random().cardinality();
                    long t2 = System.nanoTime();
                    int again = machine.run(measure, new BitSet()).random().cardinality();
                    long t3 = System.nanoTime();
                    System.out.printf("%8d %14.3g %15.1f (%4d) %15.1f (%4d)%n", n, GATES / ((t1 - t0) * 1e-9),
                            (t2 - t1) * 1e-3 / count, open, (t3 - t2) * 1e-3 / count, count - again);
                }
            }
        }
    }

    private Timing() {}
}
