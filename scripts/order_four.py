#!/usr/bin/env python3
"""Compute the exact minimum permutation support for every order-four square."""

import json
import sys
from collections import Counter, deque
from itertools import permutations

ORDER = 4
BLOCK_ORDER = ORDER - 1
SUM_BIT = 1 << (BLOCK_ORDER**2)
ALL_BITS = 2 * SUM_BIT - 1


def permutation_masks():
    """Encode each permutation's upper-left block and its line sum of 1."""
    for permutation in permutations(range(ORDER)):
        mask = SUM_BIT
        for row, column in enumerate(permutation[:BLOCK_ORDER]):
            if column < BLOCK_ORDER:
                mask |= 1 << (row * BLOCK_ORDER + column)
        yield mask, ALL_BITS ^ mask


def encode_positions(ones, twos):
    if ones & twos:
        raise ValueError("A ternary coordinate cannot be both 1 and 2.")
    return tuple(
        1 if ones & (1 << bit) else 2 if twos & (1 << bit) else 0
        for bit in range(BLOCK_ORDER**2 + 1)
    )


def recover_matrix(state):
    """Recover the whole square from the upper-left block and line sum."""
    *block, line_sum = encode_positions(*state)
    matrix = [block[i : i + BLOCK_ORDER] for i in range(0, len(block), BLOCK_ORDER)]
    for row in matrix:
        row.append((line_sum - sum(row)) % 3)
    matrix.append(
        [(line_sum - sum(row[j] for row in matrix)) % 3 for j in range(ORDER)]
    )
    return matrix


def exact_distances():
    """Breadth-first search using addition of either sign of each permutation."""
    generators = tuple(permutation_masks())
    zero = (0, 0)
    distances = {zero: 0}
    pending = deque([zero])

    while pending:
        ones, twos = pending.popleft()
        zeros = ALL_BITS ^ (ones | twos)
        next_distance = distances[ones, twos] + 1
        for mask, keep in generators:
            # Inside the mask, +1 cycles 0→1→2→0 and -1 reverses the cycle.
            neighbors = (
                ((ones & keep) | (zeros & mask), (twos & keep) | (ones & mask)),
                ((ones & keep) | (twos & mask), (twos & keep) | (zeros & mask)),
            )
            for neighbor in neighbors:
                if neighbor not in distances:
                    distances[neighbor] = next_distance
                    pending.append(neighbor)
    return distances


def main():
    distances = exact_distances()
    assert len(distances) == 3 ** (BLOCK_ORDER**2 + 1)
    histograms = [Counter() for _ in range(3)]
    witnesses = [None] * 3
    for state, distance in distances.items():
        ones, twos = state
        residue = 1 if ones & SUM_BIT else 2 if twos & SUM_BIT else 0
        histograms[residue][distance] += 1
        if witnesses[residue] is None or distance > distances[witnesses[residue]]:
            witnesses[residue] = state

    assert all(sum(hist.values()) == 3 ** (BLOCK_ORDER**2) for hist in histograms)
    assert [max(hist) for hist in histograms] == [6, 5, 5]
    by_sum = {}
    for residue, histogram in enumerate(histograms):
        witness = recover_matrix(witnesses[residue])
        assert all(sum(row) % 3 == residue for row in witness)
        assert all(sum(column) % 3 == residue for column in zip(*witness))
        by_sum[str(residue)] = {
            "histogram": dict(sorted(histogram.items())),
            "maximum": max(histogram),
            "witness": witness,
        }
    result = {"order": ORDER, "matrices": len(distances), "by_line_sum": by_sum}
    sys.stdout.buffer.write((json.dumps(result, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
