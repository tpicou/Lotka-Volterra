# A positive row-zero input in Profile A

This is a local saturated-mixture exclusion, not a whole-class certificate.
All masks below use the displayed species order, with species numbered 0–5.
Let a,b,c,d,e,f,g,h,i,j,k,l>0 and u>=0, and set

```
M = [-1, a, u, 0,-b, c;
     -d,-1, e, 0, 0, 0;
      0, 0,-1,-f, 0, g;
      0, 0, h,-1, i, 0;
      j, 0, 0, 0,-1, 0;
     -k, 0, 0,-l, 0,-1],    r=-M*1,    g(x)=r+M*x.
```

The u>0 specialization has canonical key `1e9530a20:140500800`.
Canonical relabelling and whole-class coverage are separate checks.

## Exact statement and guards

Select a nonempty subset of source supports {7,15,23}, both fixed supports
27 and 57, and a nonempty subset of terminal supports {44,45,46}. There are
49 such families. Every selected face must have a resident equilibrium with
all its resident coordinates strictly positive and every absent coordinate
zero. Give each selected face a strictly positive mixture weight. Then the
weighted growth vector cannot be componentwise nonpositive.

There is no additional individual invasion-sign hypothesis. In particular,
`theta=c*l*h-u>0` is a conclusion in the hypothetical saturated mixture, not
an applicability guard. The theorem allows u=0 and equality in either of the
two unused saturated rows. No unselected or auxiliary equilibrium is assumed
physical. The proof concerns the actual matrix above, including the changed
constant `r0=1-a-u+b-c`.

For original coefficients A with positive equilibrium z, set
`y_i=x_i/z_i`, `s_i=-A_ii*z_i>0`, and `M_ij=A_ij*z_j/s_i`.
The actual normalized ODE retains `y_i'=s_i*y_i*g_i(y)`. Each row's positive
speed can be divided out of a saturated mean-growth inequality; this does
not assert a common time conjugacy under independent row scaling.

## Definitions and aggregation

Put

```
P=1+ad, Q=P+bj, K=1+ck, H=1+fh+ghl,
L=K(1+fh)+ghl, J=k+ijl,
N=bjH+cfhk+cijl+ck+fh+ghl+1,
theta=clh-u, Lu=L+gku, Nu=N+u[gk+ji(f+gl)].
```

The principal determinants on 7,15,23,27,44,45,46,57 are respectively
`P, P(1+fh), Q, Q, H, Lu, H, 1+bj+cJ`. All are strictly positive.

Normalize weights separately in each source and terminal block. Write A,C
for their actual mean populations, B,D for the equilibria on 27,57, and
alpha,beta,gamma,eta>0 for the four block masses. Growth is affine, so this
operation preserves all weighted rows. Define

```
GA=g4(A), UA=-g5(A), EB=-g2(B), GB=g5(B),
GC=g1(C), VC=-g4(C), GD=g2(D), ID=-g1(D).
```

Only the source block can have nonzero row-3 growth; only the terminal block
can have nonzero row-0 growth. Saturation therefore gives

```
g3(A)<=0, g0(C)<=0,
alpha*GA<=gamma*VC, eta*GD<=beta*EB,
gamma*GC<=eta*ID, beta*GB<=alpha*UA.
```

With `p=(ae+c+u)/Q>0`, the literal equations at B give

```
B0=1-p, B4=1-jp, B3=1-h-ijp,
GB=1+kp+l(1-B3)>0.
```

At D they give `(1+bj+cJ)*GD=N+(a+u)(fij+gJ)>0`.
Rows 5 and 2 thus force UA,EB>0.

## Source comparison and actual separation

For `X=A2>0`, `T=A0-B0`, `V=B4-A4`, `R=B3-A3`, resident row differences are

```
P*T=(ae+u)*X+b*V,   GA=j*T+V,
EB=f*R-X,           g3(A)=h*X+R-i*V<=0.
```

Hence `EB<=fiV-(1+fh)X`, so V>0. Exact substitution gives

```
Pfi*GA-Q*EB=[fij(ae+u)+Q(1+fh)]X-Qf*g3(A)>0.
```

Thus GA>0, `GA/EB>Q/(Pfi)`, and saturated row 4 forces VC>0.

Let `F=1+h(f-g)-i`. The actual source equations, unaffected by u in rows
2 and 3, give `g3(7)=F`, `(1+fh)*x3(15)=F`, and
`g3(23)=F+i*x4(23)`. If physical 15 is selected, F>0, so it cannot share
the source block with 7 or 23 while `g3(A)<=0`. Thus A is either 15 alone,
or an average of a nonempty subset of 7,23. In the second case A3=0; in the
first case A4=0 and g3(A)=0.

Now use `T=A0-C0`, `X=C2-A2`, `R=C3-A3`, `Z=C5>0`, `V=A4>=0`. The common
resident equations give

```
X=-fR+gZ, R=hX-iV+g3(A),
(1+fh)X=gZ+fiV-f*g3(A)>0.
```

Also R>0: for the 7/23 block it is C3>0; for 15 alone it equals
`hgZ/(1+fh)>0`. Row 5 gives `UA=kT-lR-Z<kT`, so T>0.
Subtracting rows 0 and 1, retaining the terminal residual, gives

```
a*GC=P*T+b*V+c*Z-g0(C)+(ae+u)*X>P*T.
```

Therefore GC>0, `GC/UA>P/(ak)`, and saturated row 1 forces ID>0.

## Terminal comparison: theta is derived

Use `X=C2>0`, `W=D4>0`, `Y=C1>=0`, `E=g0(C)<=0`, and `T=D0-C0`.
Since C and D share residents 3 and 5, their literal equations give

```
C3-D3=hX-iW,       C5-D5=kT-lhX+liW,
E=K*T+aY-theta*X+(b+cli)W,
VC=jT-W,           GD=H*X-i(f+gl)W-gk*T.
```

Eliminating T gives

```
K*VC=j*theta*X-[K+j(b+cli)]W-jaY+jE,
K*GD=Lu*X+[-fiK+g(kb-li)]W+gkaY-gkE.
```

The first equation, together with VC>0, X,W>0, Y>=0 and E<=0, forces
theta>0. This is where the possibly large added coefficient u is controlled.
The exact identities

```
Lu*[K+j(b+cli)]+j*theta*[-fiK+g(kb-li)]=K*Nu,
Lu+gk*theta=K*H>0
```

give

```
K*(j*theta*GD-Lu*VC)=K*Nu*W+ja*K*H*Y-j*K*H*E>0.
```

The first term is strictly positive. Hence `GD/VC>Lu/(j*theta)`.
The proof never assumes positivity of theta to prove Lu, Nu or KH positive.

## Fixed-face comparison and contradiction

Let `T=D0-B0`, `Z=D5>0` and `b1=B1>0`. Both fixed faces lack species 2,
so the changed row-zero constant cancels in their differences. Their actual
resident equations imply

```
D4-B4=jT, D3-B3=ijT,
GB=J*T+Z, ID=dT-b1,
cZ=a*b1+(1+bj)T, a*ID=Q*T-cZ.
```

Thus `Q*GB-a*J*ID=(Q+cJ)Z>0`, and `GB/ID>aJ/Q`.
All eight rates have now been proved positive. Multiplying the four
saturated inequalities and canceling the four positive masses gives

```
(GA*GD*GC*GB)/(EB*VC*UA*ID)<=1.
```

The four strict comparisons instead bound this ratio below by
`Lu*J/(fi*j*theta*k)`. This lower bound exceeds one, since

```
Lu*J-fi*j*theta*k
 = kL+ijl(1+fh+ck+ghl)+u(gkJ+fijk)>0.
```

Every denominator is strictly positive before division. The contradiction
proves the local exclusion for all 49 families and every u>=0.

## Exact audit boundary

`verify_u.py` independently reconstructs all eight literal principal systems,
their Cramer coordinates and actual growth rows, checks the displayed face
formulas and residual identities, and verifies the claimed positive
polynomials by integer coefficients. It imports no scanner, classifier,
coverage gate or old Profile A certificate. Its receipt and full face
dictionary are separate from any finite root-coverage claim.
