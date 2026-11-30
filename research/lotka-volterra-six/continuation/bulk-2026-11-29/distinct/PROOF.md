# Three optional inputs in the distinct five-community exclusion

This is a local exclusion theorem. It is not a class verdict, a complete
boundary-support enumeration, or an end-to-end dynamical formalization.

Let a,b,c,d,e,f,g,h,i,j,k,ell be strictly positive, and m,n,t be nonnegative.
Use the literal normalized matrix below, with intrinsic growth r=-M*1:

```
M = [-1, a, 0, t, n,-b;
      0,-1, 0, 0, c, 0;
      0, m,-1, 0, d, e;
      0, 0,-f,-1, 0,-g;
      0,-h,-i, j,-1, 0;
      k, 0, 0,ell,0,-1].
```

Thus m=B21, n=B04, and t=B03. In particular **B51 remains zero**.
Take physical resident equilibria on A=26, B=28, C=37, D=44, E=51
(zero-based species labels, bit-mask supports). Assume the seven actual
growth rates A0,A5,B0,B1,C3,D4,E2 are strictly positive. Then there are no
strictly positive weights on these five faces whose weighted growth vector
is componentwise nonpositive.

All eight zero/nonzero specializations of m,n,t are included. Binding them
to canonical sign keys is a finite check separate from the analytic proof.
The verifier records the exact keys, permutations, supports, and guards.

## Actual populations and growth rates

Define

```
a0=a+n+t, d0=d+m,
P=1+bk, Q=1+ch, K=i+fj, R=1+dK, R0=1+d0K,
VD=1+ell(ef+g), T=a0k+ell, S=i+j(f+g), q=i-j,
H=1+h+S, S0=d0P+eT, VB=h+eK+gj.
```

The five face determinants are Q,R,P,VD,PQ and are strictly positive.
The displayed resident coordinates below are numerator-cleared by those
respective denominators; absent coordinates are zero:

```
A: x1_n=Q+cS, x3_n=Q(1+f+g), x4_n=Q+S.

B: x2_n=1-e-m+dS+dh,
   x3_n=1+g+ef+di+dgi+dfj-dfh+fm,
   x4_n=R+VB+mK.

C: x0_n=P-a0+b ell, x2_n=P-S0, x5_n=P-T.

D: x2_n=1-d0-d0 ell g+e ell f-ek+ell g,
   x3_n=VD+d0f+k(ef+g), x5_n=VD+d0 ell f-k.

E: x0_n=PQ-tQ+b ell Q+(ac+n)q,
   x1_n=P(Q+cq), x4_n=P(Q+q),
   x5_n=PQ-(ell+kt)Q+k(ac+n)q.
```

In particular, the added inputs have not been silently removed from the
resident equations. The exact verifier substitutes these coordinates into
all thirty full growth equations of the literal changed matrix.

Using loss labels only after they are forced, the actual growth vectors are

```
A: [ A0,      0, -A2,   0,   0,  A5]
B: [ B0,     B1,   0,   0,   0, -B5]
C: [  0, -(c-1),   0,  C3, -C4,   0]
D: [-D0, -(c-1),   0,   0,  D4,   0]
E: [  0,      0,  E2, -E3,   0,   0].
```

If a positive saturated mixture existed, rows 0,2,3,4,5 would force
D0,A2,E3,C4,B5>0, respectively. Row 1 would force c>1. The actual
source identities are

```
Q A0=(1+b)Q+(ac+n)S+t(f+g)Q,
Q A2=(e-1)Q-(d+cm)S,
PQ E3=gk(ac+n)q-Q[P(1+f)+g(ell+kt)],
g E2-e E3=g+g(d+cm)q/Q+e(1+f).
```

Consequently e>1, q>0, A0>1+b, A2<e-1, and E2>(e/g)E3. The positive
C population x2 gives `(1-d0)P>eT`, so 0<d0<1. All statements include
n=0, t=0, or m=0: their strictness is supplied by the remaining strictly
positive parameters and the forced strict loss signs.

## Actual-to-formal comparison for the terminal loss

For the scalar coefficient proof only, use the old coefficient expressions
with a replaced by a0 and d replaced by d0. This does not assert that an old
five-community configuration is physical or selected. C's resident formulas
agree literally with those old expressions, and D's resident formulas also
agree, because the changed row zero is absent from D. Its external growth
row, however, retains the term t*x3(D).

Put

```
C3_n=P+fS0+gT,
C4_n=P(j-h-1)-iS0,
D0old_n=(a0-1)VD+b d0 ell f-bk,
Li=d0(1+ell g)+ek, Lj=f(d0+ek)+gk,
D4_n=VD(1+h)+Li*i+Lj*j.
```

The exact actual loss comparison is

`D0old-D0=t*x3(D)>=0`.

In particular D0old>0, because actual D0>0. One may use the stronger
identity `VD*x3(D)=VD+d0f+k(ef+g)>0`; no extra unselected resident
equilibrium is needed. This comparison is the essential additional step
for B03. The B04 term vanishes at D, and both added inputs are incorporated
into a0 at C.

## The B5 cone and inherited strict gap

The actual B5 expression and A5 are unchanged by n,t:

```
A5=1-k+ell(f+g),
v0=1-k+ell(g+ef)=A5+ell*f*(e-1)>0,
zeta=k-1-ell*g, w=(1+f)(k-1)-ell*g,
Z=zeta*q+w*j+ell*f*h,
R B5=-v0+dZ-ell*f*m.
```

Let `R0 B5old=-v0+d0Z`. The verifier also checks the two exact old-loss
comparisons from the m-extension:

```
R0 B5old-R B5=m(Z+ell*f),
R R0(B5old-B5)=ell*f*m[1+h+gj+(d0+e)K]>=0.
```

Only the scalar coefficient cone is reused. In particular no physicality
is assumed for the formal old B point.

Define the old numerator-cleared gap

`F0=e(1+b) C3_n D4_n-g(e-1) C4_n D0old_n`.

With

```
U=e(1+b)C3_n VD+g(e-1)D0old_n P,
V=e(1+b)C3_n Li+g(e-1)D0old_n S0,
W=e(1+b)C3_n Lj-g(e-1)D0old_n P,
```

exact algebra gives `F0=U(1+h)+Vq+(V+W)j`. Here U,V>0 from the actual
guards and the preceding D0old comparison.

If w>=0, the established high-region positive-coefficient certificate,
evaluated at a0,d0, proves V+W>0 throughout e>1 and 0<d0<1, including
w=0. Thus F0>0.

If w<0, put tau=-w/(ell*f)>0. The identity
`(1+f)zeta=w-ell*g*f` gives zeta<0. Actual B5>0 in the displayed cone
identity therefore forces h>tau*j. Actual C4>0 and q>0 imply

`h<j-1-i*S0/P<j(1-S0/P)`.

It follows that d0+tau<1. The two established low-region coefficient
certificates prove V+W+U*tau>0 on this domain, separating k>=1 and
0<k<1, with the k=1 boundary included. Therefore

`F0>U+Vq+(V+W+U*tau)j>0`.

These are the original three recipes with a0>0,d0>0 substituted into
their universally quantified coefficients. Their 10,753 strictly positive
coefficients are replayed unchanged by the verifier, including the weak
region boundaries. See the original [distinct proof](../../twelve-next-2026-11-27/distinct/PROOF.md)
for the complete rational parameterizations and denominator-clearing factors.

The actual gap is at least this old gap. Precisely,

```
Factual-F0=g(e-1) C4_n t x3_n(D)>=0,
Factual=e(1+b) C3_n D4_n-g(e-1) C4_n D0_n.
```

Hence, after division by P*VD>0,

`e(1+b) C3 D4 > g(e-1) C4 D0`.

## Contradiction and exact scope

Eliminating the five strictly positive mixture weights from rows 0,2,3,4,5
would require

`E2*C3*D4*(A0*B5+B0*A5) <= A2*E3*C4*D0*B5`.

Every divisor in this elimination is positive by the seven gain guards
and the forced loss signs. But A0>1+b, A2<e-1, E2>(e/g)E3 and the
actual strict gap make the first summand on the left alone strictly larger
than the right. The remaining B0*A5 term is positive. This contradiction
proves the local theorem.

`local_certificate.py:verify()` independently reconstructs the literal
matrix's five determinants, thirty growth equations, and thirteen comparison
identities, checks all eight optional sign bindings and denominator
specializations, and replays the inherited positive-coefficient recipes.
It performs no floating-point argument. Its optional `excludes()` gate
requires exactly the selected five faces, physical resident facts on every
selected face, all seven strict growth guards, and no contradictory sign
bits. No containing superset is accepted merely because it contains these
five faces.

Whole-class use still requires complete root enumeration and every remaining
selected-subset obligation. Normalizing an original positive equilibrium
retains a positive speed in each growth row; dividing a complete mean-growth
row by that speed preserves its sign and does not assert dynamical
equivalence under independent row scaling.
