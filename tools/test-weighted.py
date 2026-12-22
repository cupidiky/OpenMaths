"""Finite diagnostic for the weighted prediction condition in the manuscript.

No Lean verdict is produced here. The inputs are packed in nonnegative
integers, with a fixed width n. Word indices 0..30 represent the empty word,
the words of length one, and so on in length then lexicographic order.
"""
from collections import Counter
from functools import lru_cache


def votes(x, words):
    return [bool((x & mask).bit_count() % 2) ^ flip for mask, flip in words]


def greedy(n, k, words):
    m = 6 * (n + 1)
    bound = k * k + 1
    count = m * m * bound
    assert count <= 2**n and len(words) == 2**bound - 1
    right = [0] * len(words)
    @lru_cache(maxsize=512)
    def power(base, exponent):
        return base**exponent

    labels = []
    for x in range(count):
        row = votes(x, words)
        # The common factor from the minimum number of successes cancels.
        low, high = min(right), max(right)
        # Positive bias means True gets more weighted predictions than False.
        bias = sum((1 if b else -1) * power(m + 1, c - low) * power(m - 1, high - c)
                   for b, c in zip(row, right))
        label = bias < 0
        labels.append(label)
        right = [c + (b == label) for b, c in zip(row, right)]
    # Independent recount in column order, including any repeated columns.
    bad = [sum((bool((x & mask).bit_count() % 2) ^ flip) != y
               for x, y in enumerate(labels)) for mask, flip in words]
    assert bad == [count - c for c in right]
    assert all((m // 2 - 1) * count < m * e for e in bad)
    # Integer form of the greedy potential bound at the final length.
    freq = Counter(right)
    score = sum(c * (m + 1)**u * (m - 1)**(count - u) for u, c in freq.items())
    assert score <= len(words) * m**count
    print(f"n={n}, k={k}, m={m}, inputs={count}, columns={len(words)}")
    print(f"correct votes per column range from {min(right)} to {max(right)}")
    print(f"minimum errors={min(bad)}, strict cutoff={(m // 2 - 1) * count // m}")
    print("All integer error inequalities and the final potential bound passed.")
    # Once the labeling has been fixed, a column containing its answers wins.
    print(f"An extra column containing this finite table has zero errors on all {count} rows.")


if __name__ == "__main__":
    # A fixed family of linear forms and their complements, including constants.
    # The last advice word repeats the constant False column.
    columns = [(i * 4099 % (1 << 16), flip) for i in range(15)
               for flip in (False, True)] + [(0, False)]
    greedy(16, 2, columns)
