# Distinct five-community exclusion

Status: complete local analytic proof with exact algebra/positive-coefficient replay. Whole-class coverage and arithmetic replay are separate artifacts.

The canonical key is `346c18460:240018400`; the occupied supports, in the displayed coordinate order, are A=26, B=28, C=37, D=44, E=51. All twelve parameters below are strictly positive. Normalize a positive full equilibrium to the all-ones vector and each diagonal coefficient to -1. The interaction matrix is

```
[-1, a, 0, 0, 0,-b]
[ 0,-1, 0, 0, c, 0]
[ 0, 0,-1, 0, d, e]
[ 0, 0,-f,-1, 0,-g]
[ 0,-h,-i, j,-1, 0]
[ k, 0, 0,ell,0,-1]
```

The growth vector is minus the row sum. Assume all residents on the five occupied faces are positive. The guarded positive growth rates are A0,A5,B0,B1,C3,D4,E2. These are actual rates, rather than their numerator-cleared counterparts, unless explicitly subscripted by `n` below.

## 1. Weighted-row reduction and necessary signs

The actual growth vectors have the form

```
A: [ A0,      0, -A2,  0,   0,  A5]
B: [ B0,     B1,   0,  0,   0, -B5]
C: [  0, -(c-1),   0, C3, -C4,   0]
D: [-D0, -(c-1),   0,  0,  D4,   0]
E: [  0,      0,  E2,-E3,   0,   0].
```

Suppose positive weights alpha,beta,gamma,delta,epsilon make every weighted growth row nonpositive. Rows 0,2,3,4,5 force D0,A2,E3,C4,B5 to be strictly positive, respectively. Row 1 also forces c>1. No nonzero-rate assumption beyond these forced strict signs is used.

Write

```
P=1+bk, Q=1+ch, RB=1+d(i+fj), VD=1+ell(ef+g),
q=i-j, T=ak+ell, S0=dP+eT, S=i+j(f+g).
```

The face denominators are Q,RB,P,VD,PQ. All are positive. The following numerator formulas follow directly from the resident equations; `distinct_certificate.py` checks all five determinants and all thirty growth equations using the displayed matrix.

```
A0_n=(1+b)Q+acS,             A2_n=(e-1)Q-dS,
A5=1-k+ell(f+g),             B0=1-a+b,
B1_n=RB+c[h+e(i+fj)+gj],
B5_n=k-1-ell(g+ef)+d(k-1-ell*g)i+df(k-1)j+ell*df*h,
C3_n=P+fS0+gT,               C4_n=P(j-h-1)-iS0,
D0_n=(a-1)VD+bd*ell*f-bk,
Li=d(1+ell*g)+ek,            Lj=f(d+ek)+gk,
D4_n=VD(1+h)+Li*i+Lj*j,
E2_n=Q(P-e*ell)+dPq+eackq,
E3_n=acgkq-Q[P(1+f)+g*ell].
```

The strict A2 loss gives e>1. The strict E3 loss gives q>0. The positive coordinate 2 on C is `(P-S0)/P`, hence 0<d<1. Also A0>1+b and A2<e-1. The exact actual-rate identity

`g E2 - e E3 = g + gdq/Q + e(1+f) > 0`

implies E2>(e/g)E3.

Eliminating weights from rows 0,2,3,4,5 gives the necessary inequality

`E2*C3*D4*(A0*B5+B0*A5) <= A2*E3*C4*D0*B5`.

For example row 5 gives beta>=A5*alpha/B5; row 0 then gives delta>=(A0+B0*A5/B5)*alpha/D0. Rows 2,3,4 give epsilon<=A2*alpha/E2, gamma<=E3*epsilon/C3, delta<=C4*gamma/D4. Every divisor is strictly positive.

It therefore suffices to prove the stronger inequality

`e(1+b) C3 D4 > g(e-1) C4 D0`.                         (1)

Indeed the already established strict comparisons give A0*E2*C3*D4>A2*E3*C4*D0; the extra term B0*A5 is positive.

## 2. The missing loss inequality compresses the coefficient cone

Work with numerator-cleared expression

`F=e(1+b) C3_n D4_n - g(e-1) C4_n D0_n`.

Its denominator relative to (1) is P*VD>0. Define

```
U=e(1+b) C3_n VD + g(e-1) D0_n P,
V=e(1+b) C3_n Li + g(e-1) D0_n S0,
W=e(1+b) C3_n Lj - g(e-1) D0_n P,
R=V+W,
w=(1+f)(k-1)-ell*g,
zeta=k-1-ell*g,
v0=1-k+ell(g+ef)=A5+ell*f*(e-1)>0.
```

In the actual guarded domain U,V are positive. Exact affine identities give

```
F=U(1+h)+V(i-j)+Rj,
B5_n=-v0+d[zeta(i-j)+wj+ell*f*h],
(1+f)zeta=w-ell*g*f.
```

If w>=0, the first certificate below proves R>0, so F>0.

If w<0, put tau=-w/(ell*f)>0. Then zeta<0. Since B5_n>0, q=i-j>0 and v0>0, its identity gives h>tau*j. Independently C4_n>0 yields

`h < j-1-i*S0/P < j(1-S0/P)`.

Consequently

`0<tau<1-S0/P=1-d-eT/P<1-d`,

so d+tau<1. The second and third certificates below prove R+U*tau>0 throughout this necessary domain. Hence

`F > U+V(i-j)+(R+U*tau)j > 0`.

This proves (1) and contradicts the weighted-row necessary inequality.

## 3. Three exact positive-coefficient certificates

All recipes use e=1+E with E>0. Parameters not explicitly changed retain their original strict positive values. The verifier expands integer polynomials and checks every nonzero coefficient is strictly positive. The recipes parameterize the complete stated regions; they are not numerical samples.

### High regime w>=0

Set

`k=1+ell*g/(1+f)+t`, `d=1/(1+u)`,

with t>=0 and u>0. Expand

`(1+f)^2 (1+u)^2 R`.

There are **2,356 positive coefficients**. At the weak boundary t=0, **1,171 terms** survive, all with positive coefficients and strictly positive remaining variables. Thus R>0 including w=0.

### Low regime w<0, k>=1

The exact defining relation for tau is `g=f*tau+(1+f)(k-1)/ell`. Put v=g-f*tau>=0 and use

```
g=f*tau+v, k=1+ell*v/(1+f),
d=x/(1+x+y), tau=y/(1+x+y),
```

where x,y>0 (take x=d/(1-d-tau), y=tau/(1-d-tau)). Expand

`(1+f)^2 (1+x+y)^3 (R+U*tau)`.

There are **4,507 positive coefficients**. At k=1, equivalently v=0, **1,524 terms** survive, all positive. Thus the boundary is strict as well.

### Low regime w<0, 0<k<1

Now g<f*tau. Put v=f*tau/g-1>0 and z=1/k-1>0. Then

```
g=f*tau/(1+v), k=1/(1+z),
ell=(1+f)z(1+v)/(f*tau*v*(1+z)),
d=x/(1+x+y), tau=y/(1+x+y),
```

with x,y>0 as above. Before the final d,tau substitution, multiply R+U*tau by

`(f*tau)^2 v^2 (1+z)^2 (1+v)^2`.

After the substitution, multiply by `(1+x+y)^4`. Every factor used for denominator clearing is strictly positive. The resulting integer polynomial has **3,890 positive coefficients**, and therefore is strictly positive.

These three recipes cover every positive k and every sign of w. No restriction on the size of a,b,c or on additional unmentioned growth rates is imposed.

## 4. Verification boundary

The standard-library certificate checks **47 exact polynomial identities** (five determinants, thirty growth equations, twelve reduction identities), the canonical matrix binding, and **10,753 positive coefficients**. It checks weak boundaries explicitly. Its cached `verify()` is called by `excludes()`; the dispatch is not a guard-only assertion. Applicability requires the exact canonical key, exact ordered five-support tuple, all occupied physical-resident facts, the seven recorded high-growth guards, and no contradictory high/low bits. Missing/malformed guards are rejected.

The earlier mixed-sign quadratic and its rational physical fixture are preserved. This proof resolves the local obstruction by retaining B5 in a compressed coefficient cone; it does not reinterpret numerical feasibility as proof. Full-class conclusions require separate fresh complete root coverage and independently replayed arithmetic obligations.
