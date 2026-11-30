# The two-gap cone is empty

Canonical case `76c490220:544400200`. This note proves the remaining local
exclusion for all 17 source/terminal families in the earlier exact reduction.
Full scanner coverage and arithmetic replay are separate tasks.

The matrix, seven physical faces, source compression and removal of terminal58
are exactly those in
`continuation/rectangle-literature-2026-11-27/positive/REDUCTION.md`.
The existing 65-identity audit checks those formulas. Assume a strictly positive
saturated mixture on a listed family. The earlier reduction gives

```
omega >= alpha/M, gamma >= K*omega/H,
F*beta >= I0*(gamma+omega), G*beta <= C,
J*gamma <= D*(1+beta).
```

Every displayed denominator and `F,G,C,H,K,M,J,D` is strictly positive.
Write `delta=x-1>0`, `X>0`, `Y<X`, `z>X`, `Z=X-Y>0`, `V=z-X>0`.
The physical resident at13 gives
`y=1-d*delta-f*X>0`; put `N=1+d-f*X=y+d*(1+delta)>0`.
Then `f*V-M=N>0`, `K=b*V+x`, `H=b*Z-x`, and
`Z*K-H*V=x*(Z+V)>0`.

The necessary cone gaps are

```
P1=alpha*G*I0*(K+H)-F*C*H*M <= 0,
P5=alpha*G*J*K-D*H*M*(G+C) <= 0.
```

## First branch: delta <= 1

Here `F=c*delta-1 <= c-1 < 1+c=I0`. The already audited four-positive-summand
identity from the earlier reduction gives `P1>0`. In detail, with
`W=X+s`, both source modes satisfy `alpha>f*W`, `b*W*G>C*H`, and

```
P1 = (alpha-f*W)*G*I0*(K+H)
   + f*(I0-F)*W*G*(K+H)
   + f*F*(b*W*G*Z+V*(b*W*G-C*H))
   + F*C*H*(f*V-M).
```

All four terms are strictly positive. This branch is incompatible with the cone.

## Second branch: delta >= 1

Normalize `p=g/h>0`, `e=1/h>0`, `r=i/h>0`, `u=theta*s`, `us=1-u`.
For source3(+7), `s=1` and `Btail=Bv>=0`; for source11, `0<s<1`
and `Btail=0`. In both modes the physical source implies `0<u<1`.
Let `R=delta+u`, `W=X+s`, `Delta=z-Y=V+Z`. The exact source and middle
identities are

```
y = p*R+e*(W+Btail),
r = (p+d)*delta+(e+f)*X = 1-p*u-e*(s+Btail),
alpha = f*W+(p+d)*R+e*W,
G = 1+k+j*X+t*delta,  G+C=j*W+t*R.
```

In particular `r>p*delta`, `N>p*R`, `alpha>f*W`, and `alpha>p*R`.
Since `delta>=1`, `R>1`; since `y<1`, `p*R<1`, hence `p<1`.
Define

```
A = 1-p+e*z > 0,
B = N+f*Z+e*Delta > f*Z > 0,
L = r-l*A, R0 = r-A.
```

Retain the actual positive resident `w` of face28. Its equations and the
terminal equation give the identities

```
r*(w-1) = p+d-(e+f)*Y,
B = A+r*(w-1),
L*k = r*j*Delta+B,
R0 = p*us-e*(s+z+Btail),
R0-L = (l-1)*A = D*A,
R0*J-D*B = w*L.
```

The right side of `L*k=r*j*Delta+B` is positive, so `L>0`.
Consequently `0<L<R0<p*us`. The factor comparison

```
delta*R-us^2 = (delta-1)*(delta+1)+u*(delta+2-u) > 0
```

now gives `r*N>p^2*delta*R>p^2*us^2>R0^2`. All comparisons are strict,
including `delta=1`. As `f*Delta>N` and `alpha>f*W`,

```
alpha*k*L > alpha*r*j*Delta > j*W*r*N
              > j*W*R0^2 > j*W*R0*L.
```

Division by the now-proved positive `L` gives `alpha*k>j*W*R0`.
Also `alpha*delta>p*R*delta>R0*R`, because `delta>=1>us`.
Together these prove the decisive coupled-row comparison

```
alpha*G > R0*(j*W+t*R) = R0*(G+C).
```

Finally the row5 gap has the exact positive decomposition

```
P5 = (alpha*G-R0*(G+C))*J*K
   + (R0*J-D*B)*(G+C)*K
   + D*(B-f*Z)*(G+C)*K
   + D*f*(Z*K-H*V)*(G+C)
   + D*H*(f*V-M)*(G+C).
```

Every factor has been proved strictly positive using actual residents. Thus
`P5>0`, contradicting the second cone inequality. This completes both branches
without a virtual full-equilibrium assumption or an unbounded coefficient
endpoint. Weak source3 invasion (`Btail=0`) and the branch interface
`delta=1` are included explicitly.

## Verification scope

`two_gap_identities.py` replays the earlier 65 face/reduction identities, then
checks every new normalized polynomial identity and the five-term final gap
using a standard-library integer polynomial ring. The independent review in
`../changed-rectangles/two-gap-independent-review.json` additionally tests the
new inequality chain at the exact rational `F>I0` fixture which refuted the old
shortcut. Generic implications are separately formalized in Lean. No
numeric optimization result is used as proof. Complete class acceptance still
requires binding all fresh scanner roots and their remaining obligations.
