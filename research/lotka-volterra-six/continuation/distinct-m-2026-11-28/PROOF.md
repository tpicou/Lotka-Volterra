# Positive input into row two: a local five-face exclusion

This is a local theorem for `1cd50aa20:c800a000`, not a class verdict.
Fresh root coverage and arithmetic replay are separate obligations. Species
indices and face masks in the proof are in the displayed order below.

Let a,b,c,d,e,f,g,h,i,j,k,ell be strictly positive and m>=0, and put r=-M*1:

```
M = [-1, a, 0, 0, 0,-b;
      0,-1, 0, 0, c, 0;
      0, m,-1, 0, d, e;
      0, 0,-f,-1, 0,-g;
      0,-h,-i, j,-1, 0;
      k, 0, 0,ell,0,-1].
```

Take physical resident equilibria on A=26, B=28, C=37, D=44, E=51.
Assume the seven actual growth rates A0,A5,B0,B1,C3,D4,E2 are positive.
There are no positive weights on these five faces making all six weighted
growth rows nonpositive. The canonical class above is the m>0 specialization;
the proof also includes m=0.

The display-to-canonical permutation is `[0,4,2,1,3,5]`. The five faces become
26,14,37,38,57, respectively. The exact canonical gain guards are
`(26,0),(26,5),(14,0),(14,4),(37,1),(38,3),(57,2)`.

## Actual rates and the changed resident formulas

Use positive loss labels only after they have been forced. The growth columns
have exactly the form

```
A: [ A0,      0, -A2,   0,   0,  A5]
B: [ B0,     B1,   0,   0,   0, -B5]
C: [  0, -(c-1),   0,  C3, -C4,   0]
D: [-D0, -(c-1),   0,   0,  D4,   0]
E: [  0,      0,  E2, -E3,   0,   0].
```

Positive saturated weights force D0,A2,E3,C4,B5>0 from rows 0,2,3,4,5;
row 1 forces c>1. Define

```
d0=d+m, P=1+bk, Q=1+ch, K=i+fj, R=1+dK, R0=1+d0K,
VD=1+ell(ef+g), T=ak+ell, S=i+j(f+g), q=i-j, H=1+h+S.
```

The principal determinants of A,B,C,D,E are Q,R,P,VD,PQ, all positive.
The exact checker reconstructs every coordinate and all thirty growth rows.

Compare the old matrix with m=0 and d replaced by d0. Its growth vector at
any population x differs only in row two:

```
g2_new(x)-g2_old_d0(x)=m(x1-x4).
```

All coordinates on A and E are unchanged because row two is nonresident.
Their row-one residency gives

```
x4(A)-1=S/Q,       x1(A)-x4(A)=(c-1)S/Q,
x4(E)-1=q/Q,       x1(E)-x4(E)=(c-1)q/Q.
```

C and D have x1=x4=0, so their entire resident and growth formulas agree
with the old formulas at d0. In particular physical C gives
`(1-d0)P>eT`, hence 0<d0<1.

The old E3 numerator is unchanged:

```
PQ E3 = acgkq-Q[P(1+f)+g ell].
```

Thus E3>0 forces q>0. The exact actual source identities are

```
Q A0=(1+b)Q+acS,
Q A2=(e-1)Q-(d+cm)S,
g E2-e E3=g+g(d+cm)q/Q+e(1+f).
```

Consequently e>1, A0>1+b, A2<e-1 and E2>(e/g)E3. Equivalently the new
A2 loss decreases and E2 gain increases relative to the old d0 formulas.
No old source comparison is assumed as an unexplained virtual equilibrium.

## The loss bound needed by the polynomial certificate

Actual B has

```
x2(B)=(1-d0-e+dH)/R,
x3(B)=1+f+g-f*x2(B),
x4(B)=H-K*x2(B).
```

Let B5^0 be the formal old B5 loss at d0. This formal point need not be
physical and is never used as a selected community. Its second coordinate is
`x2^0=(1-d0-e+d0H)/R0`. Both R and R0 are strictly positive, since d,d0,K>0.
Exact subtraction gives

```
R R0 (B5^0-B5)=ell*f*m*[1+h+gj+(d0+e)K] >= 0.
```

The right side is positive for m>0. Thus actual B5>0 implies B5^0>0.
A second, undivided verification is useful for the coefficient-cone proof:

```
v0=1-k+ell(g+ef)=A5+ell*f*(e-1)>0,
zeta=k-1-ell*g, w=(1+f)(k-1)-ell*g,
Z=zeta*q+w*j+ell*f*h,
R B5=-v0+dZ-ell*f*m,
R0 B5^0=-v0+d0 Z=R B5+m(Z+ell*f).
```

Actual B5>0 forces Z>0, so the last identity independently proves the required
old loss bound. These are polynomial identities checked over the integers.

## Reuse of the established strict gap

Use the existing distinct-five positive-coefficient certificate at parameter
d0. This reuses its scalar coefficient argument, not its whole local theorem:
in particular no physicality is asserted for the formal B above.

For reference, put S0=d0 P+eT and use the actual C,D numerators

```
C3n=P+fS0+gT, C4n=P(j-h-1)-iS0,
D0n=(a-1)VD+b*d0*ell*f-bk,
Li=d0(1+ell*g)+ek, Lj=f(d0+ek)+gk,
D4n=VD(1+h)+Li*i+Lj*j.
```

Define

```
U=e(1+b)C3n*VD+g(e-1)D0n*P,
V=e(1+b)C3n*Li+g(e-1)D0n*S0,
W=e(1+b)C3n*Lj-g(e-1)D0n*P.
```

The exact strong-gap numerator is `U(1+h)+Vq+(V+W)j`, with U,V>0.
When w>=0, the established high-region certificate proves V+W>0 for
e>1 and 0<d0<1, including w=0. When w<0, set tau=-w/(ell*f)>0.
Then zeta<0, and actual B5>0 in the undivided identity above gives h>tau*j.
Actual C4>0 gives `h<j(1-d0-eT/P)`, hence d0+tau<1. The two established
low-region certificates prove V+W+U*tau>0, including k=1. They cover k>=1
and 0<k<1 separately, with strictly positive denominator-clearing factors.

Thus the same three exact polynomial recipes prove

```
e(1+b) C3 D4 > g(e-1) C4 D0.
```

The checker replays all 10,753 positive coefficients and the weak boundaries
of those existing recipes through the unchanged public certificate.

Finally rows 0,2,3,4,5 of the assumed saturated mixture imply

```
E2*C3*D4*(A0*B5+B0*A5) <= A2*E3*C4*D0*B5.
```

Every divisor in the standard weight elimination is strictly positive, as
already derived. The strict source comparisons and the strict strong gap
make the left side strictly greater than the right side, a contradiction.

## Verification scope

`local_certificate.py` checks the literal changed matrix, five determinants,
thirty full growth equations, the source and B5 identities, both exact
canonical bindings, the old positive-coefficient recipes, and guarded use.
It does not prove root completeness or a whole-class verdict. A new scanner
run, every selected-subset obligation, malformed-guard controls, independent
mathematical review and dual arithmetic replay remain necessary.

The inherited scalar proof is
[`distinct/PROOF.md`](../twelve-next-2026-11-27/distinct/PROOF.md); its public
exact consumer is [`distinct_certificate.py`](../../distinct_certificate.py).
