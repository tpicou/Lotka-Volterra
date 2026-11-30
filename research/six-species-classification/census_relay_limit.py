"""Exhaust all admissible sign outcomes of a single rank-one relay, with an overapproximation.

Run with Python 3.9+ from any directory. The four numerical starting matrices can
vary over their entire sign classes. The 625 intermediate outcomes allow some
incompatible combinations of magnitudes. Containment holds even in this superset.
"""
from itertools import permutations, product

from classify import MOTIFS, embedding
from relay import relay_patterns


N = 6
ORDERS = tuple(permutations(range(N)))
# (sign of old species' coefficient in b, sign of its coefficient in c).
# A nonzero pair of equal signs would violate the cycle condition on the relay digon.
MARKS = ((0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (1, -1), (-1, 1))
CHAR = {-1: "-", 0: "0", 1: "+"}
VALUE = {v: k for k, v in CHAR.items()}


def encode(matrix, order):
    return "/".join("".join(CHAR[matrix[i][j]] for j in order) for i in order)


def admissible(matrix):
    def extend(first, last, seen, negatives):
        closing = matrix[first][last]
        if first != last and closing and negatives + (closing < 0) != 1:
            return False
        for nxt in range(first + 1, N):
            edge = matrix[nxt][last]
            if edge and not (seen >> nxt) & 1:
                if not extend(first, nxt, seen | (1 << nxt), negatives + (edge < 0)):
                    return False
        return True

    return all(extend(first, first, 1 << first, 0) for first in range(N))


def candidates(pattern):
    old = [[VALUE[s] for s in row] for row in pattern.split("/")]
    for marks in product(MARKS, repeat=5):
        b, c = zip(*marks)
        if not any(b) or not any(c):
            # The entire five-species matrix still occurs on the old vertices.
            continue
        matrix = [row + [x] for row, x in zip(old, b)] + [list(c) + [-1]]
        ambiguous = []
        for i, x in enumerate(b):
            for j, y in enumerate(c):
                if i == j or not x * y:
                    continue
                if old[i][j] == x * y:
                    ambiguous.append((i, j))
                    matrix[i][j] = 0
                else:
                    matrix[i][j] = -x * y
        # Removing optional arcs preserves every compulsory simple cycle.
        if not admissible(matrix):
            continue
        for signs in product((-1, 0, 1), repeat=len(ambiguous)):
            for (i, j), s in zip(ambiguous, signs):
                matrix[i][j] = s
            if admissible(matrix):
                yield matrix


def contains(host, seed):
    return embedding(seed, host.split("/")) is not None


def main():
    relays = relay_patterns()
    seen = set()
    old_count = relay_count = 0
    for parent in MOTIFS:
        for matrix in candidates(parent):
            raw = encode(matrix, range(N))
            if raw in seen:
                continue
            seen.update(encode(matrix, p) for p in ORDERS)
            if any(contains(raw, seed) for seed in MOTIFS):
                old_count += 1
            elif any(contains(raw, seed) for seed in relays.values()):
                relay_count += 1
            else:
                raise ValueError("Uncovered sign outcome: " + raw)
    if (old_count, relay_count) != (322, 303):
        raise ValueError("Unexpected orbit counts")

    # Remove every menu element containing another menu element. Only compare
    # seeds small enough to fit in each host, and require distinct named seeds.
    menu = dict(zip(("M1", "M2", "M3", "M4"), MOTIFS))
    menu.update(relays)
    redundant = {i for i, host in menu.items() for j, seed in menu.items()
                 if i != j and len(seed) <= len(host) and contains(host, seed)}
    if len(redundant) != 4 or not redundant <= relays.keys():
        raise ValueError("Unexpected set of redundant obstructions")
    print("625 admissible sign classes in the rank-one overapproximation.")
    print("322 contain an original motif; each remaining class contains a listed relay (303).")
    print("The minimal containment menu consists of 4 original motifs and 37 relays.")
    print("Redundant relay patterns: " + ", ".join(sorted(redundant)))


if __name__ == "__main__":
    main()
