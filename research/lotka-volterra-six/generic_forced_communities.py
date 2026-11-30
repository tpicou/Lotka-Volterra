"""Guarded insertion of feasible communities into an optimizing component.

Every physical endpoint is assumed to belong to the optimizing component.
The pattern must be cycle-admissible: each directed simple cycle has exactly
one negative edge. Thus every principal subsystem is nonsingular, and a
closed resident base has the same equilibrium in both physical endpoints.
Only zero entries and specified signs are used. Adding an arbitrary edge does
not preserve eligibility, and no monotonicity of permanence is asserted.
"""
from itertools import combinations
from functools import lru_cache


def bits(mask):return tuple(i for i in range(6) if mask>>i&1)


def rows_of(pattern):
    rows=pattern.split('/')
    if len(rows)!=6 or any(len(row)!=6 or row[i]!='-' or any(x not in '+-0' for x in row)
                          for i,row in enumerate(rows)):
        raise ValueError('Expected a six-species pattern with negative diagonal')
    return rows


@lru_cache(maxsize=2048)
def cycle_admissible(pattern):
    """Check every directed simple off-diagonal cycle, once per starting minimum."""
    rows=rows_of(pattern)
    for start in range(6):
        def visit(path,negative):
            last=path[-1]
            if len(path)>1 and rows[last][start]!='0':
                if negative+(rows[last][start]=='-')!=1:return False
            for following in range(start+1,6):
                if following not in path and rows[last][following]!='0':
                    if not visit((*path,following),negative+(rows[last][following]=='-')):
                        return False
            return True
        if not visit((start,),0):return False
    return True


def removal_eligible(rows,source,resident,removed):
    """Static guards for source -> resident-minus-removed -> resident."""
    if not(1<=source<63 and 1<=resident<63 and 0<=removed<6 and resident>>removed&1):return False
    base=resident^(1<<removed)
    gains=base&~source;losses=source&~base
    return bool(base and gains and source|base!=63
                and all(rows[i][removed]=='0' for i in bits(base|losses)))


def pair_eligible(rows,base,first,second):
    """Static guards for base -> either singleton addition -> joint addition."""
    if not(1<=base<63 and 0<=first<6 and 0<=second<6 and first!=second):return False
    if base>>first&1 or base>>second&1:return False
    joint=base|(1<<first)|(1<<second)
    return bool(joint<63 and rows[first][second]=='-' and rows[second][first]=='+'
                and all(rows[i][first]==rows[i][second]=='0' for i in bits(base)))


def forced_scope(pattern,active,root):
    """Return augmented scope and an explicit derivation log, without changing signs."""
    rows=rows_of(pattern);scope,high,low=root
    if not cycle_admissible(pattern):
        raise ValueError('Generic forcing requires a cycle-admissible pattern')
    if len(high)!=6 or len(low)!=6:raise ValueError('Expected six growth-sign rows')
    active=tuple(active)
    if (type(scope) is not int or scope<0 or scope>>63 or scope&1
            or any(type(s) is not int or not 1<=s<63 for s in active)
            or active!=tuple(sorted(set(active)))):
        raise ValueError('Invalid physical support')
    if any(type(v) is not int or not 0<=v<2**64 for v in (*high,*low)) or any(a&b for a,b in zip(high,low)):
        raise ValueError('Invalid growth-sign masks')
    physical=scope|sum(1<<support for support in active)
    log=[]
    while True:
        before=physical
        supports=tuple(s for s in range(1,63) if physical>>s&1)
        for resident in supports:
            for removed in bits(resident):
                base=resident^(1<<removed)
                if not base or physical>>base&1:continue
                for source in supports:
                    if not removal_eligible(rows,source,resident,removed):continue
                    gains=base&~source;losses=source&~base
                    if (all(high[i]>>source&1 for i in bits(gains))
                            and all(low[i]>>resident&1 for i in bits(losses))):
                        scope|=1<<base;physical|=1<<base
                        log.append(dict(rule='remove-unfeeding',source=source,resident=resident,
                                        removed=removed,added=[base]))
                        break
        supports=tuple(s for s in range(1,63) if physical>>s&1)
        for base in supports:
            for first in range(6):
                for second in range(6):
                    if not pair_eligible(rows,base,first,second):continue
                    joint=base|(1<<first)|(1<<second)
                    if not physical>>joint&1:continue
                    if not all(high[i]>>base&1 for i in (first,second)):continue
                    added=[s for s in (base|(1<<first),base|(1<<second)) if not physical>>s&1]
                    if added:
                        for support in added:scope|=1<<support;physical|=1<<support
                        log.append(dict(rule='singleton-pair',base=base,joint=joint,first=first,
                                        second=second,added=added))
        if physical==before:return (scope,high,low),log
