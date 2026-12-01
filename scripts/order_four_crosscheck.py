#!/usr/bin/env python3
"""Check the distances through five by enumerating distinct signed supports."""

import json
from collections import Counter
from itertools import permutations, product
from pathlib import Path


def short_representations():
    """Map ternary coordinate vectors to their shortest support through five."""
    vectors = []
    for perm in permutations(range(4)):
        positive = tuple(int(perm[i] == j) for i in range(3) for j in range(3)) + (1,)
        negative = tuple(-entry % 3 for entry in positive)
        vectors.append((positive, negative))

    def add(left, right):
        return tuple((a + b) % 3 for a, b in zip(left, right))

    best = {}

    def visit(state, first_unused, used):
        previous = best.get(state)
        if previous is None or used < previous:
            best[state] = used
        if used == 5:
            return
        for i in range(first_unused, len(vectors)):
            for vector in vectors[i]:
                visit(add(state, vector), i + 1, used + 1)

    visit((0,) * 10, 0, 0)
    return best


def main():
    short = short_representations()
    histograms = [Counter() for _ in range(3)]
    for state in product(range(3), repeat=10):
        # The analytically proved six-term upper bound applies to missing states.
        histograms[state[-1]][short.get(state, 6)] += 1
    record = Path(__file__).resolve().parents[1] / "verification" / "order-four.json"
    expected = json.loads(record.read_text())["by_line_sum"]
    for residue, histogram in enumerate(histograms):
        asserted_histogram = {
            int(distance): count for distance, count in expected[str(residue)]["histogram"].items()
        }
        if histogram != asserted_histogram:
            raise SystemExit(f"Histogram mismatch for line sum {residue}")
        witness = expected[str(residue)]["witness"]
        state = tuple(witness[i][j] for i in range(3) for j in range(3)) + (residue,)
        if short.get(state, 6) != expected[str(residue)]["maximum"]:
            raise SystemExit(f"Incorrect witness for line sum {residue}")
    print(f"Independent support enumeration agrees on all histograms and witnesses.")
    print(f"Representable within five terms: {len(short)} of {3**10}.")


if __name__ == "__main__":
    main()
