"""Which of the quark's own values gets turned, for the graphs with three nodes added. Reads a full search again."""
import search, collections, sys
def report(pool, label, graphs, core, starts):
    if not label.startswith("3"): return
    jobs = [(p, V, core, 24, 7 * i + V) for V in (11, 12) for i, p in enumerate(search.split([g for g in sorted(graphs) if 1 + max(max(r) for r in g[1]) == V], 60))]
    first = [f for r, _ in pool.imap_unordered(search.solve, jobs) for f in r]
    jobs = [(p, V, core, 400, 9 * i + V) for V in (11, 12) for i, p in enumerate(search.split([f[0] for f in first if 1 + max(max(r) for r in f[0][1]) == V], 24))]
    found = [f for r, _ in pool.imap_unordered(search.solve, jobs) for f in r]
    for q in (3, 4, 6):
        c = collections.Counter(); k = 0
        for gr, _, fo, _ in found:
            hit = {search.CORE[j] for (i, j), r in fo if r == q and j < core}
            k += any(r == q for _, r in fo)
            c.update(hit)
        print(f"1/{q}: {k} graphs; turns a copy of", dict(c.most_common()))
if __name__ == "__main__":
    search.run = report; sys.argv = ["search.py", "halves"]; search.main()
