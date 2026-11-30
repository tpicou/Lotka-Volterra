"""Check qualitative permanence certificates for every admissible four-species pattern.

Run directly with Python 3.9+. Recipient rows and donor columns use -, +, 0.
The proof of each finite implication is in FOUR_SPECIES.md.
"""
from functools import lru_cache
from itertools import combinations, permutations, product


SPECIES = range(4)
FULL = frozenset(SPECIES)
PAIRS = tuple(combinations(SPECIES, 2))
ORDERS = tuple(permutations(SPECIES))
SUBSETS = tuple(frozenset(s) for k in range(5) for s in combinations(SPECIES, k))


def path_sign(rows, path):
    sign = 1
    for j, i in zip(path, path[1:]):
        edge = rows[i][j]
        if edge == "0":
            return 0
        if edge == "-":
            sign = -sign
    return sign


def path_signs(rows, source, target, allowed):
    signs = set()
    for size in range(len(allowed) + 1):
        for middle in permutations(allowed, size):
            signs.add(path_sign(rows, (source, *middle, target)))
    return signs


def positive_reach(rows, positive, support):
    reached = positive & support
    while True:
        expanded = reached | {i for i in support if any(rows[i][j] == "+" for j in reached)}
        if expanded == reached:
            return reached == support
        reached = expanded


def contradictory_pair(species, assignment):
    for (i, s), (j, t) in combinations(zip(species, assignment), 2):
        if j in s and i in t and s - {j} == t - {i}:
            return True
    return False


def certify(rows):
    """Assumes negative diagonal and one negative edge on every simple cycle."""
    # Invasion at these supports follows from the Schur complement and x*>0.
    path_invaders = {
        s: {i for i in FULL - s if all(
            1 not in path_signs(rows, k, i, s) for k in FULL - s - {i})}
        for s in SUBSETS
    }

    @lru_cache(None)
    def terminal(prefix):
        rest = FULL - prefix
        if len(rest) <= 2:
            return True
        if len(rest) != 3:
            return False
        for cycle in permutations(rest):
            if cycle[0] == min(cycle) and all(
                -1 in path_signs(rows, j, i, prefix)
                for j, i in zip(cycle, cycle[1:] + cycle[:1])
            ):
                return False
        return True

    for positive in SUBSETS:
        if not positive_reach(rows, positive, FULL):
            continue
        supports = [s for s in SUBSETS if s != FULL and positive_reach(rows, positive, s)]
        invaders = {s: path_invaders[s] | {
            i for i in positive - s if all(rows[i][j] != "-" for j in s)
        } for s in supports}

        @lru_cache(None)
        def advance(prefix):
            if terminal(prefix):
                return True
            species = [i for i in FULL - prefix if advance(prefix | {i})]
            blockers = [[s for s in supports if prefix <= s and i not in s | invaders[s]]
                        for i in species]
            return all(contradictory_pair(species, choice) for choice in product(*blockers))

        if not advance(frozenset()):
            return False
    return True


def admissible(rows):
    for length in range(2, 5):
        for cycle in permutations(SPECIES, length):
            if cycle[0] != min(cycle):
                continue
            signs = [rows[i][j] for j, i in zip(cycle, cycle[1:] + cycle[:1])]
            if "0" not in signs and signs.count("-") != 1:
                return False
    return True


def census():
    # All off-diagonal pair types except the two forbidden same-sign 2-cycles.
    pairs = ("00", "+0", "0+", "-0", "0-", "+-", "-+")
    seen = set()
    labelled = orbits = 0
    for entries in product(pairs, repeat=6):
        rows = [["-"] * 4 for _ in SPECIES]
        for (i, j), (a, b) in zip(PAIRS, entries):
            rows[i][j], rows[j][i] = a, b
        key = "".join("".join(row) for row in rows)
        if key in seen:
            continue
        orbit = {"".join(rows[i][j] for i in order for j in order) for order in ORDERS}
        seen.update(orbit)
        if admissible(rows):
            if not certify(rows):
                raise AssertionError("Missing certificate for " + "/".join(map("".join, rows)))
            labelled += len(orbit)
            orbits += 1
    if (len(seen), labelled, orbits) != (7**6, 42433, 1837):
        raise AssertionError((len(seen), labelled, orbits))
    return labelled, orbits


if __name__ == "__main__":
    labelled, orbits = census()
    print(f"Certified all {labelled:,} admissible labeled four-species patterns "
          f"in {orbits:,} permutation classes.")
