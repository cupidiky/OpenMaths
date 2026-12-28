"""Exact small-table checks for the partial witness inequalities of §91."""
from itertools import product
from math import prod


def column(m, guess, labels, n):
    return prod(m + 1 if (guess ^ labels) & 1 << j == 0 else m - 1 for j in range(n))


def perturb():
    count = 0
    sharp = 0
    for n in range(1, 7):
        for m in (2, 6, 12):
            table = [column(m, 0, a, n) for a in range(1 << n)]
            for states in product(range(3), repeat=n):
                a = sum(1 << j for j, t in enumerate(states) if t == 1)
                extra = sum(1 << j for j, t in enumerate(states) if t == 2)
                e = extra.bit_count()
                for guess in range(1 << n):
                    left = table[guess ^ a ^ extra] * (m - 1) ** e
                    right = table[guess ^ a] * (m + 1) ** e
                    assert left <= right
                    if e and guess == (a | extra):
                        assert left == right
                        sharp += 1
                    count += 1
    print("score comparisons", count, "positive-error equalities witnessed", sharp)


def covering():
    count = 0
    for blocks in product(range(8), repeat=4):
        for positives in range(1, 8):
            if any((b & positives).bit_count() > 1 for b in blocks):
                continue
            r = min(sum((b >> j) & 1 for b in blocks)
                    for j in range(3) if (positives >> j) & 1)
            assert r * positives.bit_count() <= len(blocks)
            count += 1
    print("exclusive cover comparisons", count)


def actual_scale():
    n, z = 18, 4
    m = 6 * (n + 1)
    size = m * m * (z + 1)
    assert size <= 2**n and size % 2 == 0
    b = size // 2
    e = b // (2 * (m + 1))
    # Each column has exactly b matches before the unknown labels are filled.
    assert ((m + 1) * (m - 1))**b * (m + 1)**e <= m**size * (m - 1)**e
    # Two copies of each of b+e blocks, with at most one positive per block.
    assert 2 * (b + e) == 65262
    print("n", n, "rows", size, "certified positives", b, "extra positives allowed", e)


if __name__ == "__main__":
    perturb()
    covering()
    actual_scale()
