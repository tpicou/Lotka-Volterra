"""A rooted cycle incompatible with an absorbing comparison of two growth rows."""


def excludes_root(pattern, record, witness):
    """Check the shared input, the offset witness A, and the forbidden community B.

    The caller supplies a propagated scanner root with its physical resident
    signs. A and B must both be communities of that root. A compatible support
    taken only from the component envelope gives no such root exclusion.
    """
    if type(witness) is not list or len(witness) != 5 or any(type(v) is not int for v in witness):
        return False
    i, j, k, a, b = witness
    if len({i, j, k}) != 3 or any(s not in range(6) for s in (i, j, k)):
        return False
    if not (1 <= a < 63 and 1 <= b < 63):
        return False
    rows = pattern.split('/')
    if len(rows) != 6 or any(len(row) != 6 or set(row) - set('0+-') for row in rows):
        return False
    if rows[i][i] != '-' or rows[j][j] != '-' or '-' in (rows[i][j], rows[j][i]):
        return False
    if rows[i][k] == '0' or rows[i][k] != rows[j][k]:
        return False
    if any(rows[s][t] != '0' for s in (i, j) for t in range(6) if t not in (i, j, k)):
        return False
    scope, high, low = record
    if not (scope & (1 << a) and scope & (1 << b)):
        return False
    for face in (a, b):
        if any(not high[r] & (1 << (face ^ (1 << r))) for r in range(6) if face & (1 << r)):
            return False
    return bool(a & (1 << i) and not a & (1 << j)
                and b & (1 << j) and not b & (1 << i)
                and low[j] & (1 << a))
