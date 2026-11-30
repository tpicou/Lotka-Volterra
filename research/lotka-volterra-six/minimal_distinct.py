"""The two B03 sign classes with a=0, n>0, and a nested source face."""
from functools import lru_cache

from bulk_optional import verify as verify_optional
from downward_gate import bind_profile, physical_selection, relabel
from exact_polynomials import Ring


PROFILES = {(0x1CECA8420, 0xA028020): (0, 3),
            (0x2CD930A10, 0x5900800): (2, 1)}
KEYS = frozenset(PROFILES)
COMMON = {28, 37, 44, 51}
SOURCES = {26, 27}
EXTRAS = {29, 58}
GAINS = ((28, 0), (28, 1), (37, 3), (44, 4), (51, 2))


@lru_cache(None)
def bindings():
    result = {}
    for key, (i, j) in PROFILES.items():
        rows = list(map(list, "-000+-/0-00+0/00-0++/00--0-/0--+-0/+00+0-".split("/")))
        rows[i][j] = "+"
        result[key] = bind_profile(key, rows)
    return result


def eligible(key, active, record):
    displayed = physical_selection(key, active, record, bindings())
    if displayed is None:
        return False
    faces = set(displayed)
    if not (COMMON <= faces <= COMMON | SOURCES | EXTRAS and faces & SOURCES):
        return False
    p = bindings()[key]
    gains = list(GAINS)
    gains.extend((s, i) for s in faces & EXTRAS for i in range(6) if not s & (1 << i))
    return all(record[1][p[i]] & (1 << relabel(s, p)) for s, i in gains)


@lru_cache(None)
def verify():
    inherited = verify_optional("distinct")
    ring = Ring(tuple("bcdefghijklmnt") + ("theta", "u", "v"))
    b,c,d,e,f,g,h,i,j,k,ell,m,n,t,theta,u,v = map(ring.variable, ring.names)
    P, Q, K = 1+b*k, 1+c*h, i+f*j
    R, S, d0 = 1+d*K, i+j*(f+g), d+m
    matrix = [[-1,0,0,t,n,-b], [0,-1,0,0,c,0], [0,m,-1,0,d,e],
              [0,0,-f,-1,0,-g], [0,-h,-i,j,-1,0], [k,0,0,ell,0,-1]]
    a0numer = (1+b)*Q+n*S+t*(f+g)*Q
    A5 = 1-k+ell*(f+g)
    A = [0, Q+c*S, 0, Q*(1+f+g), Q+S, 0]
    nested = [a0numer, *A[1:]]

    def growth(row, coordinates):
        return sum((a*(x-Q) for a,x in zip(matrix[row], coordinates)), ring(0))

    def equal(label, left, right):
        if (left-right).terms:
            raise ValueError(label)

    equal("source row 0", growth(0, A), a0numer)
    equal("source row 5", growth(5, A), Q*A5)
    for row in range(6):
        delta = (-a0numer if row == 0 else k*a0numer if row == 5 else ring(0))
        equal("nested source growth", growth(row, nested), growth(row, A)+delta)
        if (27 >> row) & 1:
            equal("nested resident equation", growth(row, nested), ring(0))
    x2Dnum = 1-d0-d0*ell*g+e*ell*f-e*k+ell*g
    equal("virtual source gain", e*A5, x2Dnum+(e-1+d0)*(1+ell*g))
    x3Bnum = 1+g+e*f+d*i+d*g*i+d*f*j-d*f*h+f*m
    x4Bnum = R+h+e*K+g*j+m*K
    B0num = (1+b)*R+t*(x3Bnum-R)+n*(x4Bnum-R)
    B5num = (k-1)*R-ell*(x3Bnum-R)
    equal("B compensation", k*B0num-B5num,
          P*R+(k*t+ell)*(x3Bnum-R)+k*n*(x4Bnum-R))
    equal("weighted source substitution",
          (1-theta)*a0numer*v+u*(Q*A5+theta*k*a0numer)-(a0numer*v+u*Q*A5),
          theta*a0numer*(k*u-v))
    return inherited["inherited_positive_coefficient_count"] == 10753


def excludes(key, active, record):
    return eligible(key, active, record) and verify()
