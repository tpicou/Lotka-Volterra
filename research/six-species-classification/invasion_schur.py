"""Necessary conditions on every subset of the permanent resident prefix.

The sign of each actual Schur entry is a linear test on the corresponding
bordered-minor terms times a positive equilibrium coordinate. See PIVOT-CERTIFICATES.md.
"""
from itertools import combinations, permutations, product
from invasion_hybrid import hybrid_query
from invasion_query import polynomials, setup


def schur_query(pattern, optional=False, flux=False):
    from classify import MOTIFS
    rows=pattern.split("/")
    n=len(rows)
    if n!=6:
        raise ValueError("Six species required.")
    base=hybrid_query(pattern,optional,int(flux),"qv" if flux else "q")
    polys=polynomials(setup(pattern,optional)[0])
    lines=[]
    for d in range(1,5):
        for residents in combinations(range(n),d):
            active="(and "+" ".join("h"+str(i) for i in residents)+")"
            if d==4:
                lines.append(f"(assert (not {active}))")
                continue
            H=sum(1<<i for i in residents)
            rest=tuple(i for i in range(n) if i not in residents)
            choices={}
            for i,j in permutations(rest,2):
                terms=[]; possible=set()
                for (mask,k),v in sorted(polys[H,i].items()):
                    if k!=j:continue
                    c=-v; possible.add("+" if c>0 else "-")
                    term=f"z{mask}_{k}"
                    if abs(c)!=1:
                        term=f"(* {abs(c)} {term})"
                    terms.append(term if c>0 else f"(- {term})")
                signs={}
                if terms:
                    expression=terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
                    name=f"cH{H}_{i}_{j}"
                    lines.append(f"(define-fun {name} () Real {expression})")
                    for sign in possible:
                        op=">" if sign=="+" else "<"
                        signs[sign]=f"({op} {name} 0)"
                choices[i,j]=signs
            bad=[]
            lengths=(3,) if d==3 else range(2,len(rest)+1)
            for k in lengths:
                for cyc in permutations(rest,k):
                    if cyc[0]!=min(cyc):continue
                    edges=[choices[j,i] for i,j in zip(cyc,cyc[1:]+cyc[:1])]
                    variants=[('-',)*3] if d==3 else product(*(tuple(e) for e in edges))
                    for signs in variants:
                        if signs.count('-')==1 or any(s not in e for s,e in zip(signs,edges)):continue
                        bad.append("(and "+" ".join(e[s] for s,e in zip(signs,edges))+")")
            if d==1:
                for motif in MOTIFS:
                    req=[(i,j,c) for i,row in enumerate(motif.split('/')) for j,c in enumerate(row)
                         if i!=j and c!='0']
                    for perm in permutations(rest):
                        if all(c in choices[perm[i],perm[j]] for i,j,c in req):
                            bad.append("(and "+" ".join(choices[perm[i],perm[j]][c] for i,j,c in req)+")")
            expr="(or "+" ".join(bad)+")" if bad else "false"
            lines.append(f"(assert (=> {active} {expr}))")
    return base.replace("(check-sat)","\n".join([*lines,"(check-sat)"]))
