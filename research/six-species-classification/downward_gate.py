"""Coordinate binding and physical-record checks for the downward-cube theorems."""
from itertools import permutations

from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks


def bind_profile(key, rows):
    """Find the unique map from the proof's literal coordinates to this class."""
    if (len(rows) != 6 or any(len(row) != 6 or set(row) - set("-+0") for row in rows)
            or any(rows[i][i] != "-" for i in range(6)) or canonical_masks(rows) != key):
        raise ValueError(f"Literal matrix does not have canonical key {key}")
    target = pattern_from_masks(*key).split("/")
    matches = [p for p in permutations(range(6))
               if all(rows[i][j] == target[p[i]][p[j]] for i in range(6) for j in range(6))]
    if len(matches) != 1:
        raise ValueError(f"Expected a unique literal permutation for {key}")
    return matches[0]


def relabel(mask, perm):
    return sum(1 << perm[i] for i in range(6) if mask & (1 << i))


def physical_selection(key, active, record, bindings):
    """Return displayed supports only when each selected resident basis is physical."""
    if (type(key) is not tuple or len(key) != 2 or any(type(v) is not int for v in key)
            or key not in bindings):
        return None
    if (type(active) not in (list, tuple) or not active
            or any(type(s) is not int or not 1 <= s < 63 for s in active)
            or tuple(active) != tuple(sorted(set(active)))):
        return None
    if type(record) not in (list, tuple) or len(record) != 3:
        return None
    scope, high, low = record
    if type(scope) is not int or not 0 < scope < 2**63 or scope & 1:
        return None
    if any(type(signs) not in (list, tuple) or len(signs) != 6 for signs in (high, low)):
        return None
    if any(type(v) is not int or not 0 <= v < 2**64 for signs in (high, low) for v in signs):
        return None
    if any(h & l for h, l in zip(high, low)):
        return None
    for s in active:
        if not scope & (1 << s):
            return None
        for i in range(6):
            if s & (1 << i) and not high[i] & (1 << (s ^ (1 << i))):
                return None
    perm = bindings[key]
    inverse = tuple(perm.index(i) for i in range(6))
    return tuple(sorted(relabel(s, inverse) for s in active))
