"""Strict H09 source/terminal application with w=B[2][4]>0 and B[4][3]=0."""
from functools import lru_cache
from itertools import combinations

from h09_exact import verify as verify_identities
from downward_gate import bind_profile, physical_selection, relabel

PROFILES = {
    (0x5A190A618, 0x580100010): "",
    (0x66650AA28, 0x26100020): "n",
    (0x2ECC2214C, 0x2C8002000): "p",
    (0x723D12164, 0x23802000): "np",
}
KEYS = frozenset(PROFILES)
FAMILIES = frozenset(
    tuple(sorted((*sources, 27, 57, *terminals)))
    for sources in ((7,), (23,), (7, 23), (15,))
    for pool in ((44, 45, 46), (44, 46, 60))
    for size in range(1, len(pool) + 1)
    for terminals in combinations(pool, size)
)


@lru_cache(None)
def bindings():
    result = {}
    for key, optional in PROFILES.items():
        rows = ('---000', '0-++0' + ('+' if 'p' in optional else '0'),
                '+0-' + ('+' if 'n' in optional else '0') + '++',
                '0-0-+-', '+-00-0', '000+0-')
        result[key] = bind_profile(key, rows)
    return result


def eligible(key, active, record):
    faces = physical_selection(key, active, record, bindings())
    if faces not in FAMILIES:
        return False
    perm = bindings()[key]
    high = record[1][perm[4]]
    return all(high & (1 << relabel(s, perm)) for s in (7, 15) if s in faces)


@lru_cache(None)
def verify():
    return verify_identities()


def excludes(key, active, record):
    if not eligible(key, active, record):
        return False
    if verify()['status'] != 'PASS':
        raise ValueError('H09 identities')
    return True
