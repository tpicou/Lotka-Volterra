"""Exact witness, guard and relabelling audits of generic community insertion.

This does not replace the complete SMT certificate replay for any class.
"""
from fractions import Fraction as Q
from itertools import permutations
import hashlib,json
from pathlib import Path
from generic_forced_communities import bits,rows_of,removal_eligible,pair_eligible,forced_scope,cycle_admissible
from witness_faces import equilibrium

HERE=Path(__file__).resolve().parent
BASE='-0000+/0-+0-0/00-+00/00--0-/0+00--/-00++-'


def require(ok,reason):
    if not ok:raise ValueError(reason)


def moved(mask,p):return sum(1<<p[i] for i in bits(mask))


def actual_control(matrix,rates,seeds,same_component):
    pattern='/'.join(''.join('+' if x>0 else '-' if x<0 else '0' for x in row) for row in matrix)
    data={s:equilibrium(matrix,rates,bits(s)) for s in range(64)}
    feasible={s for s,(x,_) in data.items() if 0<s<63 and all(x[i]>0 for i in bits(s))}
    require(set(seeds)<=feasible,'Control uses an infeasible physical endpoint')
    high=[0]*6;low=[0]*6
    for s,(_,growth) in data.items():
        if s==63:continue
        for i in range(6):
            if not s>>i&1:(high if growth[i]>0 else low)[i]|=1<<s
    root=(sum(1<<s for s in seeds),tuple(high),tuple(low))
    augmented,log=forced_scope(pattern,tuple(sorted(seeds)),root)
    physical={s for s in range(1,63) if augmented[0]>>s&1}
    require(physical<=feasible,'Forced a nonpositive resident community')
    edges={(s,t) for s in feasible for t in feasible if t&~s and s|t!=63
           and all(data[s][1][i]>0 for i in bits(t&~s))
           and all(data[t][1][i]<=0 for i in bits(s&~t))}
    if same_component:
        def reachable(start,reverse=False):
            found={start}
            while True:
                more=found|{b if not reverse else a for a,b in edges if (a if not reverse else b) in found}
                if more==found:return found
                found=more
        component=reachable(seeds[0])&reachable(seeds[0],True)
        require(set(seeds)<=component,'Control endpoints are not in one component')
        require(physical<=component,'Forced an endpoint outside the optimizing component')
    for step in log:
        if step['rule']=='remove-unfeeding':
            middle=step['added'][0]
            require((step['source'],middle) in edges and (middle,step['resident']) in edges,
                    'Incorrect exact removal path')
        else:
            for middle in (step['base']|(1<<step['first']),step['base']|(1<<step['second'])):
                require((step['base'],middle) in edges and (middle,step['joint']) in edges,
                        'Incorrect exact singleton-addition path')
    return dict(initial=sorted(seeds),forced=sorted(physical-set(seeds)),steps=log,
        feasible_communities=len(feasible),same_component_checked=same_component,
        full_equilibrium_positive=all(x>0 for x in data[63][0]))


def verify_generic_forcing():
    rows=rows_of(BASE);checks=[]
    require(removal_eligible(rows,41,14,1),'Baseline removal rejected')
    require(pair_eligible(rows,12,1,4),'Baseline pair rejected')
    for i in (0,2,3,5):
        for sign in '+-':
            altered=list(map(list,rows));altered[i][1]=sign
            require(not removal_eligible(altered,41,14,1),'Lost a protected removal zero')
            checks.append(('protected-removal-zero',i,1,sign))
    for i in (2,3):
        for j in (1,4):
            for sign in '+-':
                altered=list(map(list,rows));altered[i][j]=sign
                require(not pair_eligible(altered,12,1,4),'Lost a protected pair zero')
                checks.append(('protected-pair-zero',i,j,sign))
    require(not removal_eligible(rows,14,14,1),'Accepted a path with no gained species')
    require(not removal_eligible(rows,43,14,1),'Accepted the removed species as a loss')
    for sign in '0+':
        altered=list(map(list,rows));altered[1][4]=sign
        require(not pair_eligible(altered,12,1,4),'Accepted an unsupported pair sign')
    # Both lemmas are activated, without inventing new sign flags in the closure.
    scope=(1<<41)|(1<<14)|(1<<30);high=[0]*6;low=[0]*6
    high[2]=1<<41;high[1]=high[4]=1<<12;low[0]=low[5]=1<<14
    original=(scope,tuple(high),tuple(low))
    require(cycle_admissible(BASE),'Baseline cycle-admissibility failed')
    inadmissible=[]
    for name,signs in [('positive two-cycle',('+','+')),('negative two-cycle',('-','-'))]:
        altered=list(map(list,rows));altered[2][3],altered[3][2]=signs
        pattern='/'.join(map(''.join,altered))
        require(pair_eligible(altered,12,1,4),'Fixture should retain the local pair guards')
        require(not cycle_admissible(pattern),'Invalid two-cycle was accepted')
        try:forced_scope(pattern,(),original)
        except ValueError:pass
        else:raise ValueError('Generic closure accepted '+name)
        inadmissible.append(name)
    # With unit positive off-diagonal entries, the first fixture's base12
    # subsystem is [-1,1;1,-1], determinant zero. Distinct base equilibria
    # cannot be identified merely because the added columns vanish there.
    require(Q(-1)*Q(-1)-Q(1)*Q(1)==0,'Singular-base fixture is not singular')
    inadmissible.append('singular closed resident base rejected by positive-cycle guard')
    augmented,log=forced_scope(BASE,(),original)
    require(augmented[0]>>12&1 and augmented[0]>>28&1,'Missing chained insertion')
    require(augmented[1:]==original[1:],'Growth flags were changed')
    for p in permutations(range(6)):
        target=[['0']*6 for _ in range(6)]
        for i in range(6):
            for j in range(6):target[p[i]][p[j]]=rows[i][j]
        pattern='/'.join(map(''.join,target));new_high=[0]*6;new_low=[0]*6
        for i in range(6):
            for s in range(64):
                if high[i]>>s&1:new_high[p[i]]|=1<<moved(s,p)
                if low[i]>>s&1:new_low[p[i]]|=1<<moved(s,p)
        new_scope=sum(1<<moved(s,p) for s in range(64) if scope>>s&1)
        result,_=forced_scope(pattern,(),(new_scope,tuple(new_high),tuple(new_low)))
        expected=sum(1<<moved(s,p) for s in range(64) if augmented[0]>>s&1)
        require(result[0]==expected,'Closure changed under relabelling')
    malformed=[(-1,(),high,low),(1<<63,(),high,low),(scope,(14,14),high,low),
               (scope,(True,),high,low),(scope,(),[0]*5,low),(scope,(),[-1]*6,low),
               (scope,(),high,high)]
    for bad_scope,active,h,l in malformed:
        try:forced_scope(BASE,active,(bad_scope,h,l))
        except ValueError:pass
        else:raise ValueError('Malformed generic input was accepted')
    matrix=[[Q(1 if x=='+' else -1 if x=='-' else 0) for x in row] for row in rows]
    rates=list(map(Q,['-1/4','2','0','2','1','-1']))
    positive=actual_control(matrix,rates,(14,30,41),False)
    require(positive['full_equilibrium_positive'],'Positive control lost its full equilibrium')
    require(12 in positive['forced'] and 28 in positive['forced'],'Positive control missed either rule')
    witness=next(row for row in json.loads((HERE/'witnesses-pruned.json').read_text()) if row['sample']=='N1')
    negative=actual_control([list(map(Q,row)) for row in witness['A']],list(map(Q,witness['r'])),
                           tuple(witness['cycle']),True)
    return dict(protected_zero_cases=len(checks),other_static_rejections=4,malformed_rejections=len(malformed),
        inadmissible_rejections=inadmissible,
        relabellings=720,positive_rational_control=positive,N1_exact_component_control=negative,
        source_sha256=hashlib.sha256((HERE/'generic_forced_communities.py').read_bytes()).hexdigest(),
        arithmetic='exact fractions; no floating-point arithmetic or mocked satisfiability result')


if __name__=='__main__':print(json.dumps(verify_generic_forcing(),indent=2))
