"""Finite checks of the stopping-prefix obstruction. No Lean verdicts here."""
from itertools import product
from collections import Counter


def counts(n, width):
    """Multiplicities of the first width symbols, allowing any number of other symbols."""
    if width == 0:
        yield ()
        return
    for k in range(n + 1):
        for tail in counts(n - k, width - 1):
            yield (k,) + tail


def check():
    totals = Counter()
    vectors = {d: list(counts(d, d)) for d in range(1, 7)}
    for prices in product(*(range(i + 1, 7) for i in range(6))):
        totals["price prefixes"] += 1
        jobs = sorted((c * r, i) for i, c in enumerate(prices)
                      for r in range(1, 6 // c + 1))
        good = True
        for d in range(1, 7):
            load = sum(d // c for c in prices)
            assert load == sum(deadline <= d for deadline, _ in jobs)
            good = good and load <= d
            assert good == all(k < deadline for k, (deadline, _) in enumerate(jobs)
                               if deadline <= d)
            if good:
                prefix = [i for _, i in jobs[:d]]
                prefix.extend([d] * (d - len(prefix)))
                assert all(c * (prefix.count(i) + 1) > d for i, c in enumerate(prices[:d]))
                totals["schedulable horizons"] += 1
            if load > d:
                totals["overloaded deadlines"] += 1
                for v in vectors[d]:
                    assert any(c * (missed + 1) <= d for c, missed in zip(prices, v))
                    totals["overload histograms"] += 1
    for d in range(4097):
        load = sum(d // (2 ** (i + 1)) for i in range(d.bit_length()))
        assert load == d - d.bit_count()
    totals["dyadic loads"] = 4097
    for name, count in totals.items():
        print(name, count)


if __name__ == "__main__":
    check()
