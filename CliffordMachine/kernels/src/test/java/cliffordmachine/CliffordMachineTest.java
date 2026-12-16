package cliffordmachine;

import dev.supirvast.vastir.tools.Accelerator;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import java.util.BitSet;
import java.util.Random;
import java.util.function.IntFunction;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/** The kernels on both backends, against the row-by-row specification and against the full state vector. */
class CliffordMachineTest {

    /** Around the edges of a word: the stabilizers start at bit {@code n}, and the last word is full or is not. */
    private static final int[] SIZES = {1, 2, 3, 5, 8, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 100};

    private static Accelerator accelerator;

    @BeforeAll
    static void open() {
        accelerator = new Accelerator();
    }

    @AfterAll
    static void close() {
        accelerator.close();
    }

    private static CliffordMachine gpu(int n) {
        assumeTrue(accelerator.capabilities().gpuAvailable(), "no Vulkan device");
        CliffordMachine machine = CliffordMachine.gpu(accelerator, n);
        assertTrue(machine.onDevice());
        return machine;
    }

    @Test
    void theGpuFollowsTheSpecification() {
        followsTheSpecification(CliffordMachineTest::gpu, 4);
    }

    @Test
    void theCpuFollowsTheSpecification() {
        followsTheSpecification(CliffordMachine::cpu, 1);
    }

    private static void followsTheSpecification(IntFunction<CliffordMachine> make, int circuits) {
        int determined = 0, ones = 0, open = 0;
        for (int n : SIZES) {
            try (CliffordMachine machine = make.apply(n)) {
                for (int seed = 0; seed < circuits; seed++) {
                    Random rnd = new Random(1000L * n + seed);
                    Circuit c = random(n, 30 * n + 60, 0.15, rnd);
                    BitSet coins = coins(c, rnd);
                    Reference reference = new Reference(n);
                    reference.run(c, coins);
                    machine.reset();
                    CliffordMachine.Outcomes got = machine.run(c, coins);
                    String what = "n = " + n + ", seed " + seed;
                    assertEquals(c.measurements(), got.count(), what);
                    assertEquals(reference.random, got.random(), what);
                    assertEquals(reference.bits, got.bits(), what);
                    same(reference, machine.tableau(), what);
                    for (int k = 0; k < got.count(); k++) {
                        if (got.random().get(k)) {
                            open++;
                        } else {
                            determined++;
                            ones += got.bits().get(k) ? 1 : 0;
                        }
                    }
                }
            }
        }
        System.out.println("outcomes: " + open + " random, " + determined + " determined, " + ones + " of them 1");
        assertTrue(open > 100 && ones > 100 && determined - ones > 100, "both kinds of measurement are exercised");
    }

    /** Every outcome is one the state vector allows, with chance a half exactly when the machine says it was random. */
    @Test
    void theGpuAgreesWithTheStateVector() {
        for (int n = 1; n <= 8; n++) {
            try (CliffordMachine machine = gpu(n)) {
                for (int seed = 0; seed < 6; seed++) {
                    Random rnd = new Random(77L * n + seed);
                    Circuit c = random(n, 150, 0.2, rnd);
                    machine.reset();
                    CliffordMachine.Outcomes got = machine.run(c, coins(c, rnd));
                    StateVector state = new StateVector(n);
                    int k = 0;
                    for (int o = 0; o < c.size(); o++) {
                        if (c.code(o) != Circuit.MEASURE) {
                            state.gate(c.code(o), c.a(o), c.b(o));
                            continue;
                        }
                        long[] w = state.split(c.a(o));
                        int outcome = got.bits().get(k) ? 1 : 0;
                        String what = "n = " + n + ", seed " + seed + ", measurement " + k;
                        assertTrue(w[outcome] > 0, what + ": an outcome of chance 0");
                        assertEquals(got.random().get(k) ? w[outcome] : 0, w[1 - outcome], what);
                        state.collapse(c.a(o), outcome);
                        k++;
                    }
                }
            }
        }
    }

    /** More gates, and then more measurements, than one upload holds, the second run going on from the first. */
    @Test
    void aLongCircuitIsCutUp() {
        int n = 20;
        Random rnd = new Random(5);
        Reference reference = new Reference(n);
        try (CliffordMachine machine = gpu(n)) {
            Circuit gates = random(n, 140_000, 0, rnd);
            Circuit measurements = random(n, 12_000, 0.8, rnd);
            machine.run(gates, new BitSet());
            reference.run(gates, new BitSet());
            same(reference, machine.tableau(), "gates");
            BitSet coins = coins(measurements, rnd);
            CliffordMachine.Outcomes got = machine.run(measurements, coins);
            reference.run(measurements, coins);
            assertEquals(reference.random, got.random());
            assertEquals(reference.bits, got.bits());
            same(reference, machine.tableau(), "measurements");
        }
    }

    /** A thousand qubits, scrambled, then every one measured twice: the second time nothing is open. */
    @Test
    void aThousandQubitsFollowTheSpecification() {
        int n = 1000;
        Random rnd = new Random(9);
        Circuit c = random(n, 20_000, 0, rnd);
        for (int a = 0; a < 2 * n; a++) {
            c.measure(a % n);
        }
        BitSet coins = coins(c, rnd);
        Reference reference = new Reference(n);
        reference.run(c, coins);
        try (CliffordMachine machine = gpu(n)) {
            CliffordMachine.Outcomes got = machine.run(c, coins);
            assertEquals(reference.random, got.random());
            assertEquals(reference.bits, got.bits());
            assertEquals(-1, got.random().nextSetBit(n));
            same(reference, machine.tableau(), "a thousand");
        }
    }

    /** One qubit spread over 500: the first outcome is a coin, and every other repeats it. */
    @Test
    void aLongEntangledChainAgreesWithItself() {
        int n = 500;
        Circuit c = new Circuit(n).h(0);
        for (int a = 1; a < n; a++) {
            c.cnot(a - 1, a);
        }
        for (int a = 0; a < n; a++) {
            c.measure(a);
        }
        BitSet coins = new BitSet();
        coins.set(0);
        try (CliffordMachine machine = gpu(n)) {
            CliffordMachine.Outcomes got = machine.run(c, coins);
            assertEquals(1, got.random().cardinality());
            assertTrue(got.random().get(0));
            assertEquals(n, got.bits().cardinality());
        }
    }

    private static void same(Reference want, CliffordMachine.Tableau got, String what) {
        for (int i = 0; i < 2 * want.n; i++) {
            assertEquals(want.r[i], got.r(i), what + ": sign of row " + i);
            for (int j = 0; j < want.n; j++) {
                if (want.x[i][j] != got.x(i, j) || want.z[i][j] != got.z(i, j)) {
                    throw new AssertionError(what + ": row " + i + ", qubit " + j);
                }
            }
        }
    }

    private static Circuit random(int n, int size, double measured, Random rnd) {
        Circuit c = new Circuit(n);
        for (int k = 0; k < size; k++) {
            int a = rnd.nextInt(n);
            if (rnd.nextDouble() < measured) {
                c.measure(a);
            } else {
                int code = rnd.nextInt(n > 1 ? 7 : 5);
                c.add(code, a, code >= Circuit.CZ ? (a + 1 + rnd.nextInt(n - 1)) % n : 0);
            }
        }
        return c;
    }

    private static BitSet coins(Circuit c, Random rnd) {
        BitSet coins = new BitSet();
        for (int k = 0; k < c.measurements(); k++) {
            coins.set(k, rnd.nextBoolean());
        }
        return coins;
    }
}
