"""Small finite diagnostics for the quantifiers in the last unproved hypothesis.

This is separate from Lean and never emits an OMA verdict. A single length
cannot establish the required uniform complexity-theoretic conclusion.
"""
from itertools import product


def words(bound):
    return [w for length in range(bound + 1) for w in product((0, 1), repeat=length)]


def slice_table(n, k):
    # A test using the first two advice bits as a truth table on length one.
    # On longer inputs it depends only on the first input bit.
    xs = list(product((0, 1), repeat=n))
    advice = words(k * k)
    d = k * (k - 1)
    rows = [tuple(a[x[0]] if len(a) > x[0] else 0 for x in xs) for a in advice]
    predictions = failures = 0
    min_perfect = len(advice)
    for labels in product((0, 1), repeat=len(xs)):
        predictions += 1
        perfect = rows.count(labels)
        min_perfect = min(perfect, min_perfect)
        # Repetitions and order leave the consistent pool unchanged.
        # Retain the cap on the number of distinct examples.
        for mask in range(1 << len(xs)):
            if mask.bit_count() >= 3 * (k + 1):
                continue
            hist = [i for i in range(len(xs)) if (mask >> i) & 1]
            pool = [row for row in rows if all(row[i] == labels[i] for i in hist)]
            if len(pool) <= 2**d:
                continue
            if all(4 * sum(row[i] == bit for row in pool) > 3 * len(pool)
                   for i, bit in enumerate(labels)):
                failures += 1
                break
        else:
            if perfect > 2**d:
                raise AssertionError("finite diagnostic contradicts the counting implication")
    print(f"n={n}, k={k}: {len(advice)} words, threshold {2**d}, "
          f"{predictions - failures}/{predictions} labelings meet the slice condition, "
          f"minimum perfect word count {min_perfect}")


def majority_test(bound):
    # Empty advice yields false. Advice (bit, suffix) yields
    # bit OR 'suffix is the one witness'. Check the strict inequalities.
    advice = words(bound)
    witness = (1,) * (bound - 1)
    baseline = sum(bool(a) and a[0] == 1 for a in advice)
    accepted = sum(bool(a) and (a[0] == 1 or a[1:] == witness) for a in advice)
    total = len(advice)
    if not (2 * baseline < total < 2 * accepted and 4 * accepted <= 3 * total):
        raise AssertionError((bound, baseline, accepted, total))
    print(f"B={bound}: yes votes {baseline}/{total} without a witness, "
          f"{accepted}/{total} with one witness")


if __name__ == "__main__":
    for n in (1, 2, 3):
        slice_table(n, 2)
    for bound in (1, 2, 4, 9, 16):
        majority_test(bound)
