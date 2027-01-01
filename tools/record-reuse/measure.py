"""Time, memory and number of terms, by length and by overlap. Random generic turns, so that nothing cancels.

    python measure.py <program> [files of circuits]

Length: the chain of the benchmark (A, and each other record overlapping the next), 8 circuits each. Overlap: one circuit in which w other records are
all open at once. Time and memory are of the whole process, memory by GetProcessMemoryInfo on Windows and by wait4 elsewhere.
"""
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path

MENU = [(2, 3), (3, 4), (4, -3), (5, 12), (12, -5), (99, 100)]


def case(word, rng):
    spins = sum(m in word[k + 1:] for k, m in enumerate(word))
    return {"meetings": word, "signal": [rng.choice(MENU) for _ in word[1:]], "spins": [rng.choice(MENU) for _ in range(spins)]}


def chain(n):
    """A 1 A 2 1 3 2 ... n n-1 A n, as in the benchmark."""
    word = [0, 1, 0]
    for i in range(2, n + 1):
        word += [i, i - 1]
    return word + [0, n]


def wide(w):
    """A, half of the others, A, the other half, then all again in the same order, with A before the last of them."""
    others = list(range(1, w + 1))
    h = w // 2
    return [0] + others[:h] + [0] + others[h:] + others[:-1] + [0] + others[-1:]


def gates(word, rng):
    """The same meetings with H and T gates: on the signal between meetings, and on a record after each meeting that is not its last."""
    some = lambda w: [g for _ in range(2) for g in (["h", w], [rng.choice(["t", "tdg"]), w])]
    out, last = [], len(word) - 1 - word[::-1].index(0)
    for k, m in enumerate(word):
        if k == last:
            start = len(out)
        out.append(["cx", 0, m + 1])
        out += some(m + 1) if m in word[k + 1:] else []
        out += some(0) if k < len(word) - 1 else []
    return {"gates": out, "record": 1, "from": start}


def run(program, text, *options):
    with tempfile.TemporaryFile() as f:
        f.write(text.encode()); f.seek(0)
        t = time.perf_counter()
        p = subprocess.Popen([program, *options], stdin=f, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        err = p.stderr.read().decode()
        if os.name == "nt":
            p.wait()
            t = time.perf_counter() - t
            import ctypes
            from ctypes import wintypes as w
            class C(ctypes.Structure):
                _fields_ = [("cb", w.DWORD), ("faults", w.DWORD)] + [(k, ctypes.c_size_t) for k in ("peak", "b", "c", "d", "e", "f", "g", "h")]
            c = C(); c.cb = ctypes.sizeof(c)
            assert ctypes.windll.psapi.GetProcessMemoryInfo(w.HANDLE(int(p._handle)), ctypes.byref(c), c.cb)
            peak = c.peak
        else:
            _, status, use = os.wait4(p.pid, 0)
            t = time.perf_counter() - t
            p.returncode = os.waitstatus_to_exitcode(status)
            peak = use.ru_maxrss * 1024
    assert p.returncode == 0, err
    return t, peak / 2 ** 20, err


def main():
    program = str(Path(sys.argv[1]).resolve())
    rng = random.Random(7)

    def row(name, words, circuits, make=case):
        text = "".join(json.dumps(make(w, rng)) + "\n" for w in words)
        best = min((run(program, text) for _ in range(3)), key=lambda r: r[0])
        terms = run(program, text, "--stats")[2].split("at most ")[1].split()[0]
        print(f"{name:>8} {len(words[0]):>9} {circuits:>9} {best[0] * 1000:>9.0f} {best[1]:>8.0f} {terms:>8}", flush=True)

    head = f"{'meetings':>9} {'circuits':>9} {'ms':>9} {'peak MB':>8} {'terms':>8}"
    for name in sys.argv[2:]:
        text = Path(name).read_text()
        t, peak, _ = min((run(program, text) for _ in range(3)), key=lambda r: r[0])
        print(f"{Path(name).stem:>8} {text.count(chr(10)):>7} circuits {t * 1000:>6.0f} ms {peak:>4.0f} MB", flush=True)
    if sys.argv[2:]:
        return
    print("By length\n" + f"{'others':>8} " + head)
    for n in [4, 64, 128, 256, 512, 1024, 2048]:
        row(n, [chain(n)] * 8, 8)
    print("By overlap\n" + f"{'open':>8} " + head)
    for w in [2, 4, 6, 8, 10, 12, 14]:
        row(w, [wide(w)], 1)
    print("With H and T gates, by length\n" + f"{'others':>8} " + head)
    for n in [4, 64, 256, 1024]:
        row(n, [chain(n)] * 8, 8, gates)
    print("With H and T gates, by overlap\n" + f"{'open':>8} " + head)
    for w in [2, 4, 6, 8, 10]:
        row(w, [wide(w)], 1, gates)


if __name__ == "__main__":
    main()
