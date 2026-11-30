# Complete distinct-face exclusion with four optional inputs

This is a local analytic exclusion, not a whole-class verdict. It covers
the exact selected face lists `(26,28,37,44,50)`, `(26,28,37,44,51)`, and
`(26,28,37,44,50,51)`. Whole-class use still requires an exhaustive replay
of every remaining selected-support obligation.

Let the twelve base parameters be strictly positive and let `m,n,t,p>=0`.
Use intrinsic growth `r=-M*1` and the literal matrix

```
M = [-1, a, 0, t, n,-b;
      0,-1, 0, 0, c, 0;
      0, m,-1, 0, d, e;
      0, 0,-f,-1, 0,-g;
      0,-h,-i, j,-1, 0;
      k, p, 0,ell,0,-1].
```

Write `A=26,B=28,C=37,D=44,F=50,E=51`, using zero-based species bits.
All selected resident equilibria must be physical. Assume the six shared
strict actual gains `A0,A5,B0,B1,C3,D4>0`. In the E-only case additionally
assume `E2>0`; in either case containing F additionally assume `F2>0`.
Then no strictly positive mixture of the selected growth vectors is
componentwise nonpositive. **No sign guard on F0 is required.**

## Actual coefficients and identities

Put

```
a0=a+n+t, d0=d+m, K=k+p,
P=1+bk, Q=1+ch, L=i+fj, R=1+dL, VD=1+ell(ef+g),
T=a0*k+ell+p, S0=d0*P+e*T, S=i+j(f+g), q=i-j,
VB=h+eL+gj.
```

All denominators are positive. The respective face determinants are
`Q,R,P,VD,Q,PQ`. The following resident coordinates are numerators with
those denominators; coordinates absent from a face are zero:

```
A: x1_n=Q+cS, x3_n=Q(1+f+g), x4_n=Q+S.
B: x2_n=1-e-m+dS+dh,
   x3_n=1+g+ef+di+dgi+dfj-dfh+fm, x4_n=R+VB+mL.
C: x0_n=P-a0+b(ell+p), x2_n=P-S0, x5_n=P-T.
D: x2_n=(1-d0)(1+ellg)+eellf-eK,
   x3_n=VD+d0f+K(ef+g), x5_n=VD+d0ellf-K.
F: x1_n=Q+cq, x4_n=Q+q, x5_n=Q(1-k-ell)+pcq.
E: x0_n=(P-t+bell)Q+(ac+n-bpc)q,
   x1_n=P(Q+cq), x4_n=P(Q+q),
   x5_n=PQ-(ell+kt)Q+[k(ac+n)+pc]q.
```

Define the loss labels by the following actual growth vectors; positivity
of the loss labels is deduced below rather than assumed:

```
A: [ A0,      0, -A2,   0,   0,  A5]
B: [ B0,     B1,   0,   0,   0, -B5]
C: [  0, -(c-1),   0,  C3, -C4,   0]
D: [-D0, -(c-1),   0,   0,  D4,   0]
F: [ F0,      0,  F2, -F3,   0,   0]
E: [  0,      0,  E2, -E3,   0,   0].
```

The exact verifier reconstructs all six determinants, all thirty-six
growth equations, and the identities used below directly from M. In
particular it retains every optional coefficient in the actual equations.
Useful formulas are

```
A0=1+b+(ac+n)S/Q+t(f+g),
A2=e-1-(d+cm)S/Q,
F0=P-t+bell+(ac+n-bpc)q/Q,
F2=1-e(k+ell)+(d+cm+epc)q/Q,
F3=gpcq/Q-[1+f+g(k+ell)],
PQ*E3=g[k(ac+n)+pc]q-Q[P(1+f)+g(ell+kt)],
gF2-eF3=g+g(d+cm)q/Q+e(1+f),
gE2-eE3=g+g(d+cm)q/Q+e(1+f).
```

## Forced signs and the compensated source

First take the five-face F case and suppose its positive weights are
`alpha,beta,gamma,delta,phi`. Rows 2,5,3,4 respectively force
`A2,B5,F3,C4>0`. Row 1 also forces `c>1`, although the scalar argument
does not need this last fact. The source formulas give
`e>1`, `0<A2<e-1`, and `q>0`. In particular `gF2>eF3` and
`(f+g)F2>e>A2`.

With `Hsrc=ac+n+(b/e)(d+cm)>0`, exact expansion gives the retained source
identity

```
F2*A0+A2*F0 = (1+b/e)(F2+A2)
             + Hsrc*(F2*S+A2*q)/Q
             + t*((f+g)*F2-A2).
```

Every displayed remainder is positive or nonnegative, including when any
optional input vanishes. Therefore

`F2*A0+A2*F0 > ((e+b)/e)*F2 > ((e+b)/g)*F3 > 0`.

Rows 2 and 5 give
`alpha>=F2*phi/A2` and `beta>=A5*alpha/B5`. Since
`A0+B0*A5/B5>0`, the row-0 source satisfies

```
A0*alpha+B0*beta+F0*phi
 >= [(A0+B0*A5/B5)*F2/A2+F0]*phi > 0.
```

Row 0 thus forces `D0>0` regardless of the sign of F0. Rows 3 and 4 give
`delta<=C4*F3*phi/(C3*D4)`. Substitution into row 0, with the preceding
lower bound, gives the necessary inequality

```
G50 = F2*C3*D4*(A0*B5+B0*A5)
      + A2*F0*C3*D4*B5
      - A2*F3*C4*D0*B5 <= 0.                 (1)
```

This ordering of substitutions never multiplies an inequality by F0.

In the five-face E case the five rows directly force
`D0,A2,E3,C4,B5>0`, and the source formulas give `e>1,q>0`,
`A2<e-1`, `A0>1+b`, and `E2>(e/g)E3`. The corresponding necessary
inequality is

`G51=E2*C3*D4*(A0*B5+B0*A5)-A2*E3*C4*D0*B5<=0`.       (2)

## A shared scalar gap

Under either set of forced signs, we prove the actual scalar inequality

`H50=(e+b)C3*D4-g(e-1)C4*D0>0`.                       (3)

Only actual physical C and D, the actual B5 cone, and the already forced
signs enter this argument. In particular no formal unselected point is
assumed physical.

For the coefficient calculation introduce the larger formal loss

```
D0old_n=(a0-1)VD+b*d0*ell*f-bK,
D0old=D0old_n/VD=D0+t*x3(D)>0.
```

Also write

```
C3_n=P+fS0+gT,
C4_n=P(j-h-1)-iS0,
Li=d0(1+ellg)+eK, Lj=f(d0+eK)+gK,
D4_n=VD(1+h)+Li*i+Lj*j.
```

Replacing D0 by D0old can only decrease H50. After multiplying by the
positive denominator `P*VD`, the smaller expression has the identity

```
Hformal_n=U(1+h)+Vq+Rc*j,
U=(e+b)C3_n*VD+g(e-1)D0old_n*P>0,
V=(e+b)C3_n*Li+g(e-1)D0old_n*S0>0,
W=(e+b)C3_n*Lj-g(e-1)D0old_n*P,
Rc=V+W.
```

Physical C gives `(1-d0)P-eT>0`, hence `0<d0<1`. To handle a possibly
negative Rc, retain the actual B5 constraint. Set

```
omega=(1+f)(K-1)-ellg,
zeta=K-1-ellg,
v0=1-K+ell(g+ef),
Z=zeta*q+omega*j+ell*f*h.
```

The exact identities are

```
e[1-K+ell(f+g)] = VD*x2(D)+(e-1+d0)(1+ellg)>0,
v0=1-K+ell(f+g)+ell*f*(e-1)>0,
R*B5=-v0+d*Z-ell*f*m.
```

Here the last line uses the actual base d, while d0=d+m. Thus `Z>0`.
If `omega>=0`, the first certificate below gives `Rc>0`, proving (3).
If `omega<0`, put `tau=-omega/(ell*f)>0`. Then `zeta<0`, and `Z>0`
with q>0 implies `h>tau*j`. Since `C4_n>0`,

`h<j(1-S0/P)`, hence `(1-d0-tau)P-eT>0`.               (4)

The last two certificates give `Rc+U*tau>0`. Consequently

`Hformal_n=U+Vq+U(h-tau*j)+(Rc+U*tau)j>0`,

which again proves (3). The stronger full budget (4), including eT,
is essential in these two certificates.

## Three exact coefficient certificates

The generator uses integer sparse polynomials; it performs no floating
point tests. In this subsection write `a=a0`, `d=d0`, and `e=1+E` with
E>0. Keep the definitions of U,V,W,Rc above, including K=k+p. Every
substitution denominator below is strictly positive. A substitution
`X=N/D` is cleared by multiplying by `D^deg_X` before collecting terms.
Joint substitutions use the maximum total degree in their stated group.

1. **omega>=0.** Put `d=1/(1+u)` with u>0, let
   `z=(1-d)P-eT>0`, and substitute

   ```
   b=[(1+u)(eT+z)-u]/(u*k),
   k=K/(1+s), p=K*s/(1+s),
   K=1+ell*g/(1+f)+w,
   ```

   where `s=p/k>=0` and `w=omega/(1+f)>=0`. Applied in that order
   to Rc, the d, b, joint(k,p), and K degrees are 2,2,4,4. The resulting
   integer polynomial has **52,610 strictly positive coefficients**.

2. **omega<0 and K>=1.** Put `v=g-f*tau>=0`, so
   `g=f*tau+v` and `K=1+ell*v/(1+f)`. From (4) choose
   `d=x/D`, `tau=y/D`, `D=1+x+y`, with x,y>0, and
   `z=(1-d-tau)P-eT>0`. Substitute, in order, into Rc+U*tau:

   ```
   g=f*tau+v;
   (d,tau)=(x/D,y/D);
   b=[D(eT+z)-1]/k;
   (k,p)=(K/(1+s),K*s/(1+s));
   K=1+ell*v/(1+f).
   ```

   The joint(d,tau), b, joint(k,p), and K clearing degrees are 3,2,4,4.
   The resulting polynomial has **86,127 strictly positive coefficients**.
   The boundary v=0 is exactly K=1.

3. **omega<0 and K<1.** Use the same d,tau and full-budget substitution
   for b. Put `w=1/K-1>0` and `v=f*tau/g-1>0`. Then

   ```
   g=f*tau/(1+v), K=1/(1+w),
   ell=(1+f)*w*(1+v)/(f*tau*v*(1+w)),
   (k,p)=(K/(1+s),K*s/(1+s)).
   ```

   After the joint(d,tau) and b clearing degrees 2 and 2, collect terms
   by `(g,k,p,ell)` exponents `(pg,pk,pp,pl)`. Their maximum g degree,
   joint(k,p) degree, ell degree, and joint(k,p,ell) degree are respectively
   `G=2,KP=4,L=3,N=4`. For each remaining coefficient polynomial C, its
   substituted contribution is exactly

   ```
   C*(f*y)^(pg+L-pl)*s^pp*(1+f)^pl*w^pl*v^(L-pl)
    *(1+w)^(N-pk-pp-pl)*(1+s)^(KP-pk-pp)
    *D^(G+pl-pg)*(1+v)^(G+pl-pg).
   ```

   This clears the joint substitution by the positive factor
   `(f*y)^L*v^L*(1+w)^N*(1+s)^KP*D^G*(1+v)^G`.
   The resulting polynomial has **116,840 strictly positive coefficients**.

The transformations cover their regions: in the low regions the inverse
budget parameters are `x=d/(1-d-tau)` and `y=tau/(1-d-tau)`; all other
inverse formulas are stated above. Positivity of b is an existing physical
parameter condition; it need not hold for every point of the larger
certificate parameter domain. Proving positivity on that larger domain
is sufficient.

All remaining variables are strictly positive except s,w in case 1,
s,v in case 2, and s in case 3. The verifier explicitly sets every
nonempty subset of these weak variables to zero and checks that a
nonempty strictly positive polynomial remains. In particular the numbers
of terms when all weak variables vanish are 4,634, 5,504, and 30,610.
Thus every certificate is strictly positive on its entire required
domain, including optional-input and region boundaries. Their total
inventory is **255,577 positive coefficients**.

## Contradiction and the six-face case

For F, the compensated source gives

```
F2*(A0*B5+B0*A5)+A2*F0*B5 > ((e+b)/g)*F3*B5.
```

Together with `A2<e-1`, (3) implies
`G50>(F3*B5/g)*H50>0`, contradicting (1). This proves the five-face
F theorem for every value of F0.

For E, `A0>1+b`, `E2>(e/g)E3`, and
`e(1+b)>e+b` imply the same comparison with E in place of F. Hence
`G51>(E3*B5/g)*H50>0`, contradicting (2). This directly proves the
five-face E theorem; no old sufficient inequality or coefficient theorem
is imported.

Finally suppose both F and E are selected. Their actual resident and
growth formulas give

```
x0(E)=F0/P>0,
E2=F2+e*k*x0(E), E3=F3+g*k*x0(E).
```

Thus physical E forces F0>0 and E2>0. If F3<=0, F has a nonnegative
growth vector; deleting its positive weight leaves a saturated positive
mixture on A,B,C,D,E, which has just been excluded. If F3>0 then q>0
and

`F2*E3-F3*E2=k*x0(E)*(gF2-eF3)>0`.

Replace the positive F weight phi by additional E weight `phi*F3/E3`,
merging it with E's existing positive weight. Row 3 is unchanged, row 2
strictly decreases, row 0 strictly decreases, and the other rows are
unchanged. This again contradicts the five-face E theorem. No independent
F0 guard is needed in the six-face gate because it follows from the
selected physical E point.

## Exact verification and scope

`actual_algebra.py` verifies 64 polynomial identities, including all six
literal resident systems. `coefficient_certificates.py` reconstructs the
three integer coefficient certificates and all weak-boundary checks.
`local_certificate.py` exposes `bindings()`, `verify()`, and
`excludes(key,active,record)`. Its exact canonical sign bindings cover the
sixteen zero/nonzero optional profiles. It requires all selected physical
bits and exactly the stated seven strict gains; it does not extend the
theorem to arbitrary selected supersets. Its receipt binds the proof,
verifiers, binding source, and integer polynomial engine by SHA-256.

The files in the earlier `bulk-2026-11-29` campaign remain unchanged.
