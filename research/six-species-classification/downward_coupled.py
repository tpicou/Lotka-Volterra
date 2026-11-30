"""Local coupled-source exclusions at the eight reviewed zero-coefficient profiles."""
from functools import lru_cache
from itertools import permutations
from math import prod

import coupled57
import coupled_extension
import coupled_t
from downward_gate import bind_profile, physical_selection, relabel
from exact_polynomials import Ring


# Each entry gives the positive optional coefficients and the deleted base coefficient.
PROFILES = {
    (0x6AC158A08, 0x68C008008): ('ot', 'c'),
    (0x789528C10, 0x780408010): ('nt', 'c'),
    (0x7AC158A08, 0x78C008008): ('not', 'c'),
    (0x4EC158A08, 0x48C008008): ('ot', 'j'),
    (0x3C9528C10, 0x380408010): ('nt', 'j'),
    (0x5EC158A08, 0x58C008008): ('not', 'j'),
    (0x7631A8210, 0x321008200): ('mo', 'j'),
    (0x5ED198220, 0x54C008200): ('mno', 'j'),
}
KEYS = frozenset(PROFILES)
FACES = (22, 23, 41, 45, 51, 54, 57, 60)


def matrix(values, one):
    """The common normalized matrix, in the coordinates of the three proofs."""
    a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, t = values
    z = 0 * one
    return (
        (-one, z, m, z, z, -a),
        (z, -one, z, z, b, c),
        (z, z, -one, d, z, -e),
        (z, z, -f, -one, g, -n),
        (t, -h, -o, -i, -one, -j),
        (k, z, l, z, z, -one),
    )


def coefficients(key, variable, zero):
    optionals, dropped = PROFILES[key]
    return [variable(name) if name != dropped and (name < 'm' or name in optionals)
            else zero for name in 'abcdefghijklmnot']


@lru_cache(maxsize=1)
def bindings():
    result = {}
    for key in KEYS:
        signs = matrix(coefficients(key, lambda _: 1, 0), 1)
        rows = tuple(''.join({-1: '-', 0: '0', 1: '+'}[s] for s in row) for row in signs)
        result[key] = bind_profile(key, rows)
    return result


def eligible(key, active, record):
    displayed = physical_selection(key, active, record, bindings())
    if displayed in coupled_t.F57:
        return True
    if displayed not in coupled_t.F41:
        return False
    perm = bindings()[key]
    return bool(record[1][perm[2]] & (1 << relabel(41, perm)))


def _determinant(matrix, mask, one):
    indices = [i for i in range(6) if mask & (1 << i)]
    total = 0 * one
    for order in permutations(indices):
        inversions = sum(a > b for i, a in enumerate(order) for b in order[i + 1:])
        total += (-1) ** inversions * prod((-matrix[i][j] for i, j in zip(indices, order)), start=one)
    return total


@lru_cache(maxsize=1)
def verify():
    """Replay the generic polynomial identities and specialize the strict witnesses."""
    counts = (coupled_extension.verify()['exact_identities'], coupled57.verify()['new_exact_identities'],
              coupled_t.verify()['exact_identities'])
    if counts != (86, 18, 95):
        raise ValueError(f'Unexpected coupled identity inventory {counts}')
    ring = Ring(tuple('abcdefghijklmnotp'))
    for key in KEYS:
        values = coefficients(key, ring.variable, ring(0))
        literal = matrix(values, ring(1))
        # Each surviving variable is strictly positive in this exact profile.
        # p=(l+km)/(1+ak)>0, so its occurrence as an independent positive
        # variable preserves all strict bounds below.
        a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, t = values
        p = ring.variable('p')
        P, Q, F, jb = 1+a*k, 1+b*h, f+n*p, j+a*t
        D = 1+d*F+e*p
        witnesses = {f'det{face}': _determinant(literal, face, ring(1)) for face in FACES}
        witnesses.update({
            'P': P, 'Q': Q, 'Pp': l+k*m,
            'QG': Q*(1+F)+g*(i+p*(c*h+jb)+o),
            'DH': D*(1+h)+i*g*(1+e*p)+(jb*p+o)*d*g,
            'T(F-g+g v0)': F+g*(h+jb*p+o),
        })
        for label, poly in witnesses.items():
            if not poly.terms or min(poly.terms.values()) <= 0:
                raise ValueError(f'Missing strict positive witness {key} {label}')
    return {'generic_identities': counts, 'profiles': len(KEYS), 'strict_witnesses_per_profile': 14}


def excludes(key, active, record):
    if not eligible(key, active, record):
        return False
    verify()
    return True
