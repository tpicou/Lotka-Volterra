# Guarded four-support exclusion for `6a5988810:a0980010`

Use the normalized matrix of `FOUR-SUPPORTS.md`, adding the positive old
entry `B[1,4]=ell` (one-based indices), and set `r=-B*1`. All twelve
magnitudes are positive. The old-to-canonical zero-based permutation is
`(2,0,1,4,3,5)`. The old supports `(17,42,44,52)` become canonical
`(12,42,49,50)`. Assume positive resident equilibria on these four faces
and the additional growth sign `G>0` at old row5/face42, equivalently
canonical zero-based row3/face49. Then no positive saturated mixture exists.

This is a guarded selector theorem. Its finite complementary branch and
complete root/selector coverage are separate obligations.

## Actual face data and necessary parameter conditions

Retain the notation of the established four-support proof:

```
D0=1+a*g, E=1+b*e, D1=E+j*f, V=1+i*d, U=i*c+k,
D2=V+j*f, D3=V+U*h, q=k-i,
N1=q*E, N2=U-j*e, N3=U*g+j,
A=(1+d)*D0+c*h, B=d*N1-(1+c)*D1,
C=(f-1-e)*D0, D=(1+e)*D3+f*N3,
E1=(1+a)*D1, E2=(1+a)*D2,
F=a*h*j-D0*V-U*h, G=(1-g)*D1+h*N1,
H=(g-1)*D2-h*N2, W=D2*N1-D1*N2,
V2=e*V+f*U>0.
```

The changed entries are

```
A'=A+c*g*ell, E1'=E1+ell*f*q, E2'=E2+ell*V2,
F'=F+ell*D3, L17=(1-i+j)*D0+k*(h+g*ell).
```

Faces42,44,52 retain their residents. The resident numerators on17 are
`D0+a*h-ell` and `D0-h-g*ell`, divided by `D0`. The growth table is
the table in `FOUR-SUPPORTS.md` with `A,E1,E2,F,L` replaced by
`A',E1',E2',F',L17`. The four positive principal determinants remain
`D0,D1,D2,D3`.

Divide each positive mixture weight by its face determinant and scale its
weight at17 to one. Rows3 and4 give `B,C>0`, `v42>=A'/B` and
`v52<=C/D`. Row6 gives `L17<=0`, hence `i>1+j`. Row2 has the same
strictly positive numerator `D2+b*V2` at44, so `b>1`. Consequently

```
u=f-1-e>0, t=i-1-j>0, q>0,
delta=d*q-1-c>0,
```

where the last two assertions follow from
`B=delta*E-(1+c)*j*f>0`. None is borrowed without the actual row argument.
In particular `E1',E2'>0`. Under `G>0`, row5 gives `H>0` and
`v44>=G*v42/H`; row1 therefore gives `F'>0` and the necessary inequality

```
P(ell)=D*A'*(E1'*H+E2'*G)-F'*C*B*H <= 0.               (1)
```

All selected resident numerators are positive. We specifically use
`R44=(1+c)*D2-d*N2>0` and

```
Z=(1+c*g)*D3-(c*h+d)*N3
 =V-j*d-g*(d*k-c)+h*(U-c*j)>0                         (2)
```

from faces44 and52. The face17 bounds also imply
`0<ell<min(D0+a*h,(D0-h)/g)`, but the final proof below does not need to
sharpen its inequality using this interval.

## Reduction to the compensated slope

Put `Y=f*q*H+V2*G>0`. Exact expansion gives

```
P(ell)=P0+ell*L+ell^2*D*c*g*Y,
P0=D*A*(E1*H+E2*G)-F*C*B*H,
L=D*c*g*(1+a)*h*W+D*A*Y-D3*C*B*H.                    (3)
```

The established four-support positivity proof implies `P0>0` throughout
this domain. Indeed `P0<=0` would force `F>0`, and the earlier exact
comparison would give its already refuted inequality `R_b<0`. All original
face feasibility conditions remain valid: removing the additional input
increases both resident numerators at17, while the other three faces are
unchanged. The earlier positivity certificate's `b,f,i,q` substitutions
were derived above for this actual extension.

For `0<g<=1`, the archived elementary proof gives `L>0`: use
`G>=h*q*E`, `H<h*j*e`, `B<d*q*E`, `C<f*D0`,
`D>(1+e)*D3`, `A>(1+d)*D0`, `V2>f*U`, and `U>j`.
Also `W=i*B+j*e*X>0`, where `X=D1+b*f*q>0`. These yield
`D*A*V2*G>D3*C*B*H`, so (3) is positive. This includes `g=1`.

It remains to prove `L>0` for `g>1`. Define

```
rho=h*q+1-g>0, T=d*k-c=V+delta>0,
WE=q*D2-N2=i*delta+j*(f*q+e)>0,
N=rho*(D*A+j*d*D3*C)+j*h*(D*c*g*(1+a)-D3*C*delta).
```

Here `rho>0` follows from `G=rho*E-(g-1)*j*f>0`. The resident identity

```
T*rho=Z+delta*(1+h*k)+j*(d+h*c)                       (4)
```

gives the exact positive decomposition

```
T*N = Z*(D*A+j*d*D3*C)
    + delta*(1+h*k)*D*A+j*(d+h*c)*D*A
    + j*D3*C*delta*(d+h*c)+j^2*d*D3*C*(d+h*c)
    + j*h*T*D*c*g*(1+a) > 0.                         (5)
```

With all other parameters fixed, `L` is affine in `E`, with slope

```
L_E=D*c*g*(1+a)*h*WE+D*A*V2*rho-D3*C*delta*H.         (6)
```

At `E0=(g-1)*j*f/rho`, the exact value is

```
L(E0)=f*q*H*N/rho>0.                                 (7)
```

The actual `G>0` gives `E>E0`. We shall prove (6) strictly positive.
No feasibility assumption at `E=E0` is used.

## Concavity proof of the slope

The auxiliary factor `i*D*A-j*D3*C` is not always nonnegative; an exact
counterexample is archived. Retain the compensating terms instead. Set

```
S=D*(c*h*WE+(1+d)*V2*rho)-D3*u*delta*H.
```

An exact identity is

```
L_E=D0*S+D*c*h*((g-1)*WE+V2*rho).                    (8)
```

Thus it suffices to prove `S>0`. Hold `c,d,e,f,h,i,j,q` fixed and replace
`rho` by an independent variable `r`, so `g=1+h*q-r`. Then

```
D(r)=(1+e)*D3+f*(U*(1+h*q-r)+j),
H(r)=h*WE-r*D2,
S(r)=D(r)*(c*h*WE+(1+d)*V2*r)-D3*u*delta*H(r).
```

This is a strictly concave quadratic: its quadratic coefficient is
`-f*U*(1+d)*V2<0`. From (2),(4), `g>1` and `H>0`, the actual parameter lies
strictly inside the finite interval

```
r0=[delta*(1+h*k)+j*(d+h*c)]/T
   < rho < r1=min(h*q,h*WE/D2).                      (9)
```

Both endpoints have positive `S`.

At `r1=h*WE/D2`, one has `H(r1)=0`. Since `r1<=h*q`,
`g(r1)>=1` and `D(r1)>0`, giving `S(r1)>0` immediately.

At `r1=h*q`, one has `g(r1)=1` and `H(r1)=-h*N2<h*j*e`.
If `H(r1)<=0`, positivity is immediate. Otherwise, using
`D(r1)>(1+e)*D3`, `V2>f*U`, `u<f`, `delta<d*q`, and `U>j`,

```
S(r1) > D3*f*h*q*((1+e)*(1+d)*U-d*j*e) > 0.         (10)
```

For the lower endpoint, exact expansion supplies a positive certificate.
Substitute `f=1+e+u`, `i=1+j+t`, and `q=(1+c+delta)/d` into
`T^2*d^4*S(r0)`. The result has **8,752 strictly positive integer
coefficients** in the eight strictly positive variables
`c,d,e,h,j,u,t,delta`. The clearing factor is positive. Hence
`S(r0)>0`. The standard-library integer polynomial reconstruction and an
independent SymPy construction agree on every coefficient; their common
SHA-256 is

```
83c6ebba4f1bb957e1aa76922b72e724f5a731bd7d540aa6a84551c7b08a7aff
```

A concave quadratic is at least the chord between its endpoint values.
Equations (9)–(10) and the lower-endpoint certificate therefore give
`S(rho)>0`. Equation (8) gives `L_E>0`; (5)–(7) give `L>0`; and (3)
gives `P(ell)>P0>0`, contradicting (1). This proves the guarded selector
exclusion for every `g>0`.

## Verification and scope

`gain_four_certificate.py` checks 13 exact identities, reconstructs the
8,752-term positive polynomial, and verifies its positivity without a CAS.
`concavity_probe.py` independently derives the same polynomial in SymPy and
checks the complete coefficient fingerprint. The face equations and final
guard helper are separate exact checks. The positivity argument here is
written mathematics supported by exact arithmetic; the parent is formalizing
the generic concave-quadratic interval step in Lean. This is not an
end-to-end formalization of permanence or root coverage.

The complementary `G<=0` branch for the canonical core is already excluded
by existing finite rules in its relevant fresh roots; the strategy guard
audit records precisely which roots and facts are used. A complete class
certificate must still regenerate every root, dispatch that finite split
explicitly, and cover all other selected supports. No public class verdict
is asserted solely from this lemma.
