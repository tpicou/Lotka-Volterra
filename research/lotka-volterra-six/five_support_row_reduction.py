"""Five physical supports in H03 and H11. See continuation/frontier-2026-11-29."""
from functools import lru_cache

import negative_input_supports
import positive_input_supports
import six_gain_three_supports
from downward_gate import bind_profile, physical_selection, relabel
from exact_polynomials import Ring


BASE = "-0000+/0-00-0/00-+00/00--+-/0+00--/-00++-"
FACES = (12, 28, 41, 49, 50)
VARIANT = (14, 28, 41, 49, 50)
HIGH = ((0, 50), (2, 41), (3, 49), (5, 28))
LOW = (1, 49)
ROW1_LOSS = (1, 5, "-")
ROW3_LOSS = (3, 0, "-")
ROW2_GAIN = (2, 0, "+")
ROW5_GAIN = (5, 2, "+")
PROFILES = {
    (0x6A9928A10, 0x601008A00): (ROW3_LOSS, ROW5_GAIN),
    (0x6EA928420, 0x682008020): (ROW1_LOSS, ROW5_GAIN),
    (0x7259A2110, 0x501900100): (ROW3_LOSS, ROW2_GAIN),
    (0x7698A2210, 0x641020200): (ROW1_LOSS, ROW2_GAIN),
    (0x7AA868408, 0x682028008): (ROW1_LOSS, ROW3_LOSS),
    (0x6E9928A10, 0x641008A00): (ROW1_LOSS, ROW3_LOSS, ROW5_GAIN),
    (0x7659A2110, 0x541900100): (ROW1_LOSS, ROW3_LOSS, ROW2_GAIN),
}


@lru_cache(None)
def bindings():
    result = {}
    for key, edges in PROFILES.items():
        rows = [list(row) for row in BASE.split("/")]
        for i, j, sign in edges:
            rows[i][j] = sign
        result[key] = bind_profile(key, rows)
    return result


@lru_cache(None)
def verify_row_change():
    ring = Ring(tuple("abghijkmn"))
    a, b, g, h, i, j, k, m, n = map(ring.variable, ring.names)
    # On 49 the deviations of the three residents from one have denominator den.
    P = 1 + a*i
    den = P + k*h
    W = j + k*g + m  # m is zero in profiles without the input to row 5.
    M = h*W - g*den
    y0, y4, y5 = -a*W, M, -W
    checks = [
        y0 - a*y5,
        y4 + g*den + h*y5,
        y5 + i*y0 + (j+m)*den - k*y4,
        h*(den - b*M + n*W) - ((h+n*g)*den - (h*b-n)*M),
    ]
    old = (0, -1, 0, 0, -b, -n)
    resident = (0, g, 0, 0, -1, -h)
    new = (0, -(h+n*g), 0, 0, -(h*b-n), 0)
    checks.extend(h*x - n*y - z for x, y, z in zip(old, resident, new))
    if any(poly.terms for poly in checks):
        raise ValueError("Five-support row-change identity failed")


@lru_cache(None)
def verify_profile(key):
    edges = PROFILES[key]
    if ROW1_LOSS in edges:
        verify_row_change()
    if ROW2_GAIN in edges:
        positive_input_supports.verify(extra_input=ROW3_LOSS in edges)
    elif ROW5_GAIN in edges:
        six_gain_three_supports.verify_five_supports(extra_input=ROW3_LOSS in edges)
    else:
        negative_input_supports.verify()


def excludes(key, active, record):
    sources = bindings()
    if physical_selection(key, active, record, sources) not in (FACES, VARIANT):
        return False
    perm = sources[key]
    if any(not (record[1][perm[i]] >> relabel(s, perm) & 1) for i, s in HIGH):
        return False
    i, s = LOW
    if not (record[2][perm[i]] >> relabel(s, perm) & 1):
        return False
    verify_profile(key)
    return True


def check_guards():
    accepted = rejected = 0
    for key, perm in bindings().items():
        for faces in (FACES, VARIANT):
            active = sorted(relabel(s, perm) for s in faces)
            scope = sum(1 << s for s in active)
            hi, lo = [0]*6, [0]*6
            for s in active:
                for row in range(6):
                    if s & (1 << row):
                        hi[row] |= 1 << (s ^ (1 << row))
            for row, s in HIGH:
                hi[perm[row]] |= 1 << relabel(s, perm)
            row, s = LOW
            lo[perm[row]] |= 1 << relabel(s, perm)
            if not excludes(key, active, (scope, hi, lo)):
                raise ValueError("Valid five-support control rejected")
            accepted += 1
            bad = [(key, active, (scope ^ (1 << s), hi, lo)) for s in active]
            for target, flags in enumerate((hi, lo)):
                for row, mask in enumerate(flags):
                    while mask:
                        bit = mask & -mask
                        mask ^= bit
                        changed = [hi[:], lo[:]]
                        changed[target][row] ^= bit
                        bad.append((key, active, (scope, *changed)))
            bad.extend([((key[0], 0), active, (scope, hi, lo)),
                        (key, active[1:], (scope, hi, lo)),
                        (key, active, (scope, hi, hi))])
            if any(excludes(*control) for control in bad):
                raise ValueError("Invalid five-support control accepted")
            rejected += len(bad)
    return accepted, rejected
