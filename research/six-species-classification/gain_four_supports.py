"""Guarded selector theorem; no class verdict without complete root coverage."""
from functools import lru_cache
from gain_four_faces import KEY,PERMUTATION,verify_faces
from gain_four_certificate import verify as verify_slope
from gain_four_variants import verify as verify_variants
from four_supports import verify_four_supports
from extended_four_coefficients import verify as verify_effective_base
CORE=(12,42,49,50)
FAMILIES=((12,42,49,50),(12,42,50,53),(12,42,49,50,53),
          (12,14,42,49,50),(12,14,42,50,53),(12,14,42,49,50,53))


@lru_cache(maxsize=1)
def verify():
    return dict(faces=verify_faces(),slope=verify_slope(),variants=verify_variants(),
                original_four_support_dependency=verify_four_supports(),
                effective_base_dependency=verify_effective_base())


def _eligible(key,active,record):
    if type(key) is not tuple or len(key)!=2 or any(type(v) is not int for v in key) or key!=KEY:return False
    if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active) or tuple(active) not in FAMILIES:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,high,low=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (high,low)):return False
    if any(type(x) is not int or not 0<=x<2**64 for v in (high,low) for x in v):return False
    if any(h&l for h,l in zip(high,low)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(high[row]>>(s^(1<<row))&1) for s in active for row in range(6) if s>>row&1):return False
    return True


def guarded_excludes(key,active,record):
    if not _eligible(key,active,record):return False
    if 49 in active and not(record[1][3]>>49&1):return False
    verify();return True


@lru_cache(maxsize=1)
def _fast():
    from check_ordered_mixtures import FastRules
    from check_scoped_portfolios import pattern_from_masks
    return FastRules(pattern_from_masks(*KEY))


def excludes(key,active,record):
    """Analytic G>0 branch plus an explicitly checked finite G<=0 branch."""
    if not _eligible(key,active,record):return False
    verify()
    if 49 not in active or record[1][3]>>49&1:return True
    low=list(record[2]);low[3]|=1<<49
    fast=_fast();inferred=fast.signs.propagate(record[1],low)
    if inferred is None:return True
    weak_record=(record[0],*map(tuple,inferred))
    return fast.excludes(tuple(active),weak_record)
