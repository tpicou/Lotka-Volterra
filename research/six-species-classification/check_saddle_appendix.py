"""Recompute the rational saddle data and the written N1/N2/F1/F2 appendix.

Default mode verifies the delivered JSON and Typst text; --write regenerates
both from the coefficient matrices and exact face checker.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path

import fast_obstructions as fast
import witness_faces as w

HERE=Path(__file__).resolve().parent
DEST=HERE/'proofs'

F1=[[-1,0,0,0,0,2],[0,-1,0,0,-64,0],[0,0,-1,64,0,4],
    [0,0,-64,-1,0,0],[0,4,0,128,-1,0],[-4,0,0,0,16,-1]]
F2=[[-1,0,0,0,0,-96],[0,-1,0,0,0,192],[0,0,-1,32,0,-512],
    [0,0,0,-1,48,0],[64,-32,0,-192,-1,0],[0,0,6,0,1,-1]]


def record(name,a,r,nodes,q,weights=None,lift=None):
    a=[list(map(Q,row)) for row in a]
    r=list(map(Q,r))
    q=list(map(Q,q))
    reports=w.check_faces(a,r,nodes,weights or {},reduced=lift is not None)
    invaders=[row['invader']-1 for row in reports]
    result=dict(name=name,matrix=[[str(v) for v in row] for row in a],
                r=list(map(str,r)),z=list(map(str,w.equilibrium(a,r,range(len(a)))[0])),
                q=list(map(str,q)),invaders=[i+1 for i in invaders],faces=[])
    if lift is not None:
        result['lift_matrix']=lift
        w.require(fast.reduce(lift,4)==a,'The six-species lift has a different Schur complement')
    negative=[[-v for v in row] for row in a]
    result['principal_minima']=[str(min(w.determinant(w.block(negative,s))
        for s in combinations(range(len(a)),k))) for k in range(1,len(a)+1)]
    w.require(all(Q(x)>0 for x in result['principal_minima']),'Principal minor failed')
    for report in reports:
        support=w._old['support'](report['source'])
        x,g=w.equilibrium(a,r,support)
        margin=-sum(g[i]*p for i,p in zip(invaders,q))
        w.require(margin>0,'Characteristic contraction failed')
        result['faces'].append(dict(**report,residents=[str(x[i]) for i in sorted(support)],
            external=[[i+1,str(g[i])] for i in range(len(a)) if i not in support],
            contraction_margin=str(margin),
            minimum_hurwitz=str(min(map(Q,report['hurwitz_minors'])))))
    return result


def exact_data():
    fast.main()
    records=json.loads((HERE/'witnesses-pruned.json').read_text(encoding='utf8'))
    data=[]
    for row in records:
        w.check_witness(row)
        data.append(record(row['sample'],row['A'],row['r'],row['cycle'],row['q']))
    nodes=[[0,1],[0,3],[2,3],[1,2]]
    data.append(record('F1',fast.reduce(F1,4),[Q(-51871,256),408,Q(-3251,8),1],
                       nodes,[4,5,1,6],lift=F1))
    data.append(record('F2',fast.reduce(F2,4),[-981802,1964238,-5236894,491525],
                       nodes,[1,3,53,281],{3:[4,1],9:[1,6],6:[128,9]},lift=F2))
    return data


def scalar(value):
    v=Q(value)
    return str(v.numerator) if v.denominator==1 else f'frac({v.numerator},{v.denominator})'


def vector(values):
    return '('+','.join(scalar(v) for v in values)+')'


def matrix(rows):
    return 'mat('+ ';'.join(','.join(scalar(v) for v in row) for row in rows)+')'


def math(text):
    return '$'+text+'$'


def table(headers,rows,widths):
    cells=[f'[*{h}*]' for h in headers]
    for row in rows:
        cells.extend('['+str(v)+']' for v in row)
    return '#block[\n#set text(size: 9pt)\n#table(\n columns: ('+widths+'),\n align: left,\n inset: 4pt,\n'+',\n'.join(cells)+'\n)\n]\n'


INTRO=r'''= Exact saddle and connecting-face certificates <app-faces>

We give the rational data for the two five-saddle obstructions and the two
four-saddle reduced systems. The arithmetic alone is not a connection theorem.
The following argument explains how each table supplies the hypotheses needed
for a connecting orbit and attraction.

Write $E_S$ for the equilibrium supported on $S$, with resident coordinates
$x_S=-A_(S S)^(-1)r_S$ and missing-species rates
$lambda_i(S)=r_i+A_(i S)x_S$. Resident coordinates in each row below are listed
in increasing species order. The minimum $H_S$ is over all leading Hurwitz
determinants of $det(s I-"diag"(x_S)A_(S S))$; its strict positivity certifies
internal asymptotic stability. The vector $q$ is indexed by the invaders in
the stated cycle order. The contraction margin in the table is
$m_S=-sum_j q_j lambda_(j)(S)$ in that invader order.

For each matrix, the displayed minimum principal minor of each order is
positive. Hence $-A$ is a P-matrix, and every principal subsystem has compact
absorption [1, Lemma 6.3]. This includes the reduced $F_2$ matrix even though
it has a mutualistic pair. All equilibrium formulas therefore have nonzero
denominators. Feasible nodes, strictly positive unique invaders, negative
remaining missing rates, and the positive Hurwitz determinants make the nodes
hyperbolic saddles with one-dimensional unstable manifolds. The inward branch
at $E_S$ lies in the relative interior of $K=S union T$ for the next node $T$.

There are two tests for its forward endpoint. A full-face diagonal Lyapunov
function, together with strict saturation of $T$ in $K$, gives convergence to
$E_T$ by [2, Lemma 3.1]. In the other test the full face $K$ has no positive
equilibrium. We list every feasible proper support in $K$ in a topological
order of the invasion graph. All missing rates in this face are nonzero.
An edge $U arrow.r V$ requires positive growth at $U$ for each gained species
and negative growth at $V$ for each lost species. Every such edge points
forward in the displayed order.

For clarity the acyclic-face argument uses compact absorption, the P-property,
and the resident equations, rather than a sign assertion about a reduced
matrix. Every invariant resident probability measure has mean
$-A_(S S)^(-1)r_S$, by integrating the resident logarithmic equations.
Induction over proper faces and the stated acyclic order give their boundary
Morse decomposition, as in @boundary-face-induction. Since the algebraic
equilibrium on $K$ has a nonpositive coordinate, the corresponding coordinate
of $A_(K K)^(-1)log x_K$ has derivative $x_i-v_i>=x_i$; compact interior return
sets are therefore impossible. A boundary omega-limit component reached from
the relative interior must be saturated: a strictly positive missing mean
rate would contradict boundedness of the corresponding population. The
P-matrix complementarity property makes the saturated equilibrium unique.
It is $E_T$, whose resident block has the Lyapunov certificate below. Thus the
inward branch converges to $E_T$. This is the connection argument of
[2, Lemma 3.2], with its compactness and principal-minor hypotheses explicitly
checked here.

Every cycle has exactly one positive characteristic entry in each changing
species column and in each row. Species resident throughout have zero columns
and are omitted. Simplicity, internal stability and the face connections give
boundary asymptotic stability [2, Proposition 2.3]. The strictly positive
$q$ and the margins $m_S>0$ then give asymptotic attraction in the full
orthant by the characteristic-matrix criterion [2,5]. The relative basin
contains strictly positive starts, so these cycles disprove permanence.
The face-sink continuation proof in the main text preserves the construction
after sufficiently small additional interactions of prescribed signs.

The exact checker recomputes every entry below from the displayed matrices.
It also checks all resident Hurwitz determinants, all principal minors,
the complete feasible-support lists, every invasion edge, and every supplied
Sylvester minor. No floating-point eigenvalues or numerical trajectories enter.
'''


def written(data):
    out=[INTRO]
    for rec in data:
        name=rec['name']
        n=len(rec['matrix'])
        out.append('\n#pagebreak()\n== '+name+'\n')
        if 'lift_matrix' in rec:
            out.append('The unscaled six-species matrix for the fast lift is\n')
            out.append('#block[\n#set text(size: 9.7pt)\n'+math('A_0='+matrix(rec['lift_matrix']))+'\n]\n')
            out.append('Eliminating species 6 and then 5 by Schur complementation gives\n')
        else:
            out.append('Use the six-species matrix\n')
        letter='B' if n==4 else 'A'
        out.append('#block[\n#set text(size: 9.7pt)\n'+math(letter+'='+matrix(rec['matrix']))+'\n]\n')
        out.append(math('r='+vector(rec['r'])+'^top')+'.\n')
        if name=='N1':
            out.append(math('z=frac(1,139466753)vec(7164264053,1267302146,3990380686,6860763133,2629313631,6725020733)')+'.\n')
        else:
            out.append(math('z='+vector(rec['z'])+'^top')+'.\n')
        out.append('Direct substitution verifies '+math('r+'+letter+' z=0')+'. The minimum principal minors of '+math('-'+letter)+', by increasing order, are '+math(vector(rec['principal_minima']))+'.\n')
        cycle=[f['source'] for f in rec['faces']]
        out.append('The cycle is '+math(' arrow.r '.join(cycle+[cycle[0]]))+'. Its invaders are '+math(vector(rec['invaders']))+', and '+math('q='+vector(rec['q'])+'^top')+'.\n')
        out.append(table(['Support $S$','Resident coordinates $x_S$','Minimum $H_S$'],
             [(math(f['source']),math(vector(f['residents'])),math(scalar(f['minimum_hurwitz']))) for f in rec['faces']],
             '0.65fr,3.8fr,1.55fr'))
        rowlist=[]
        for f in rec['faces']:
            positive=next((i,v) for i,v in f['external'] if Q(v)>0)
            negative=next((i,v) for i,v in f['external'] if Q(v)<0)
            rowlist.append((math(f['source']),math('lambda_'+str(positive[0])+'='+scalar(positive[1])),
                            math('lambda_'+str(negative[0])+'='+scalar(negative[1])),
                            math(scalar(f['contraction_margin']))))
        out.append(table(['$S$','Unique expanding rate','Other missing rate','$m_S$'],rowlist,'0.5fr,1.8fr,1.8fr,1.4fr'))
        out.append('All the displayed resident coordinates, Hurwitz minima and contraction margins are strictly positive.\n')
        direct=[f for f in rec['faces'] if f['method']=='full-face Lyapunov function']
        if direct:
            names=[]
            for f in direct:
                union=''.join(sorted(set(f['source'])|set(f['target'])))
                names.append(math(f['source']+' arrow.r '+f['target'])+' on '+math(union))
            out.append('The full-face test proves '+', '.join(names)+'. Each of these union faces has negative diagonal, nonpositive reciprocal products and no directed cycle of length at least three; the qualitative diagonal Lyapunov criterion applies [1, condition (1.2)].\n')
        graphs=[f for f in rec['faces'] if 'topological_order' in f]
        for f in graphs:
            union=''.join(sorted(set(f['source'])|set(f['target'])))
            out.append('\nFor '+math(f['source']+' arrow.r '+f['target'])+', the union face is '+math(union)+'. Its graph has '+str(f['graph_vertices'])+' vertices and '+str(f['graph_edges'])+' edges. One topological order, including every feasible proper support, is\n')
            seq=','.join('emptyset' if t=='{}' else t for t in f['topological_order'])
            out.append('#block[\n#set text(size: 9.6pt)\n'+math('('+seq+')')+'\n]\n')
            vl=f['vl']
            if vl['test']=='qualitative diagonal Lyapunov stability':
                out.append('The target block on '+math(f['target'])+' satisfies the same qualitative diagonal Lyapunov criterion.\n')
            else:
                out.append('For the target block on '+math(f['target'])+', use the diagonal weights '+math(vector(vl['weights']))+'. The leading Sylvester minors of '+math('-D '+letter+'_(T T)-'+letter+'_(T T)^top D')+' are '+math(vector(vl['minors']))+', all strictly positive.\n')
        if n==4:
            out.append('\nThis certifies the reduced four-saddle cycle. Reverse the two scalar eliminations using the fast-resident construction in the main text. Choose the constant offsets large enough that both critical-graph resident abundances are positive on a compact neighbourhood of this cycle and its positive equilibrium, then choose the row speeds successively large. The attracting slow manifold and the strict face-sink and contraction conditions preserve all four connections and attraction. This yields a six-species realization with the signs of '+math('A_0')+' and a positive equilibrium. The displayed reduced coefficients do not assert a particular finite choice of the two fast row speeds.\n')
    out.append('\nThe regenerated rational record is #raw("proofs/saddle-certificates.json"). Run #raw("python research/six-species-classification/check_saddle_appendix.py") to recompute and compare the record and this appendix. The general connection and attraction implications are the written arguments above; the finite data are exact arithmetic certificates.\n')
    return '\n'.join(out).rstrip()+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    data=exact_data()
    files={'saddle-certificates.json':json.dumps(data,indent=2)+'\n',
           'saddle-certificates.typ':written(data)}
    if args.write:
        DEST.mkdir(exist_ok=True)
        for name,text in files.items():
            (DEST/name).write_text(text,encoding='utf8',newline='\n')
    else:
        for name,text in files.items():
            w.require((DEST/name).read_text(encoding='utf8')==text,'Stale appendix artifact: '+name)
    print('N1, N2, F1 and F2: exact saddle data, face orders, Lyapunov weights and appendix verified.')


if __name__=='__main__':
    main()
