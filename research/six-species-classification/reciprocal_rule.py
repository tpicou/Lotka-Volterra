"""Structural restrictions on failures beyond the twelve reference diagrams."""
from itertools import combinations

PAIRS = tuple(combinations(range(6), 2))


def reciprocal_edges(support):
    return [frozenset((i, j)) for i, j in PAIRS
            if (support >> (i*6+j)) & (support >> (j*6+i)) & 1]


def reciprocal_features(support):
    """Count reciprocal pairs, detect two disjoint pairs, or a two-edge path disjoint from a pair."""
    edges = reciprocal_edges(support)
    disjoint = any(e.isdisjoint(f) for e, f in combinations(edges, 2))
    path_and_edge = any(len(path) == 3 and any(path.isdisjoint(q) for q in edges)
                        for e, f in combinations(edges, 2) for path in (e | f,))
    return len(edges), disjoint, path_and_edge


def support_mask(rows):
    return sum(1 << (6*i+j) for i, row in enumerate(rows) for j, x in enumerate(row)
               if i != j and x != "0")
