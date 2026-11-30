"""Exact signed block sums for synchronizing Lotka–Volterra coordinates."""
from fractions import Fraction
from itertools import combinations, permutations, product


def possible_sums(signs):
    present = set(signs) - {"0"}
    if not present:
        return frozenset("0")
    if len(present) == 1:
        return frozenset(present)
    return frozenset("-0+")


def quotient_domains(rows, blocks):
    """Entrywise sets of possible quotient signs, for any partition."""
    n = len(rows)
    if (not n or any(len(row) != n or not set(row) <= set("0+-") for row in rows)
            or any(not block for block in blocks)
            or sorted(i for block in blocks for i in block) != list(range(n))):
        raise ValueError("Expected a sign matrix and a partition of all species")
    return [[frozenset.intersection(*(possible_sums(rows[i][j] for j in source)
                                     for i in target)) for source in blocks] for target in blocks]


def compatible_patterns(domains, negative_diagonal=True):
    """Enumerate every compatible quotient sign matrix, generating rows on demand."""
    permitted = [[sign for sign in "0+-" if sign in allowed
                  and (not negative_diagonal or i != j or sign == "-")]
                 for i, row in enumerate(domains) for j, allowed in enumerate(row)]
    n = len(domains)
    for entries in product(*permitted):
        yield "/".join("".join(entries[i:i+n]) for i in range(0, n*n, n))


def realize(rows, blocks, quotient):
    """Realize a given rational quotient by entries with exactly the requested signs."""
    domains = quotient_domains(rows, blocks)
    m = len(blocks)
    if len(quotient) != m or any(len(row) != m for row in quotient):
        raise ValueError("Quotient dimension does not match partition")
    result = [[Fraction(0) for _ in rows] for _ in rows]
    for k, target in enumerate(blocks):
        for l, source in enumerate(blocks):
            value = Fraction(quotient[k][l])
            sign = "+" if value > 0 else "-" if value < 0 else "0"
            if sign not in domains[k][l]:
                raise ValueError("Quotient coefficient incompatible with signed block sums")
            for i in target:
                pos = [j for j in source if rows[i][j] == "+"]
                neg = [j for j in source if rows[i][j] == "-"]
                positive_total = max(value, Fraction(0)) + (1 if pos and neg else 0)
                negative_total = positive_total - value
                for j in pos:
                    result[i][j] = positive_total / len(pos)
                for j in neg:
                    result[i][j] = -negative_total / len(neg)
    return result


def clone_obstruction(rows, motifs):
    """Return a six-to-five exact quotient containing a published obstruction."""
    if len(rows) != 6:
        raise ValueError("The clone catalogue uses a six-species host")
    for i, j in combinations(range(6), 2):
        if any(rows[i][k] != rows[j][k] for k in range(6) if k not in (i, j)):
            continue
        blocks = [(k,) if k != i else (i, j) for k in range(6) if k != j]
        domains = quotient_domains(rows, blocks)
        basic = [[next(sign for sign in "-0+" if sign in allowed) for allowed in row]
                 for row in domains]
        for m, motif in enumerate(motifs):
            required = [(k, l, sign) for k, row in enumerate(motif.split("/"))
                        for l, sign in enumerate(row) if sign != "0"]
            for order in permutations(range(5)):
                if all(sign in domains[order[k]][order[l]] for k, l, sign in required):
                    chosen = [row.copy() for row in basic]
                    for k, l, sign in required:
                        chosen[order[k]][order[l]] = sign
                    return {"twins": [i+1, j+1], "blocks": [[v+1 for v in block] for block in blocks],
                            "pattern": "/".join("".join(row) for row in chosen),
                            "motif": "M" + str(m+1), "embedding": [v+1 for v in order]}
    return None
