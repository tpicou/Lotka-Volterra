# Three optional interactions in the averaged-population theorem

This is a local mathematical exclusion. Complete fresh-root coverage and
independent review are separate requirements for each global class verdict.
Normalize a positive full equilibrium to one and the diagonal coefficients
to minus one. In zero-based displayed coordinates use

```
B=[-1,-a,-b, 0, 0, 0;
    0,-1, c, d, 0, p;
    e, 0,-1, n, 0, f;
    0,-g, 0,-1, h,-i;
    j,-m, 0,-k,-1, 0;
    0, 0, 0, l, 0,-1],       r=-B*1.
```

Here a,...,l are strictly positive and m,n,p are nonnegative. The theorem
covers any nonempty subset of source supports {7,15,23}, both supports 27
and 57, and any nonempty subset of terminal supports {44,45,46}. All selected
resident populations and all selected mixture weights are strictly positive.
There are 49 such families for each of the eight zero/positive profiles.
No individual invasion-sign guard is imposed.

The conclusion is that the selected growth vectors cannot have a positive
weighted sum that is nonpositive in every row. The optional-zero boundaries
are included throughout.

## Actual source and terminal averages

Normalize weights within the source and terminal groups to one and call
their actual averaged population vectors A and C. Write B0 for face27 and
D for face57; B0 here names a community, not the interaction matrix.
All source faces contain species0,1,2 and omit species5. All terminal faces
contain species2,3,5 and omit species4. Define

```
P=1+be, D0=P+ace, K=1+il, v=n+fl, dplus=d+pl,
Y=x3(B0)-1, z=x3(D)-1,
GB=g5(B0), GD=g2(D), EB=-g2(B0), UA=-g5(A).
```

The literal face equations give

```
Y=[g(c+p)+hj(a(c+p)+b)+hm(c+p)+i]/[1+dg+hk+adhj+dhm]>0,
z=[g+h(j(a+b)+m)]/[K+hk]>0,
GB=1+lY>0, GD=1+e(a+b)+v*z>ea>0.
```

Saturation in rows2 and5 forces EB,UA>0. Row3 gives g3(A)<=0,
and row0 gives g0(C)<=0. These deductions use whole averaged groups, not
separately assumed signs of their constituent communities.

Write S=x3(A), V=x4(A), T=1-S, R=1-x1(A). Since UA=lT-1>0,
we have T>0. The three resident source equations imply

```
R*D0=(dP+cn)*T+cf+Pp,
h(1-V)-gR=i+T-g3(A)>0.
```

Thus 0<R<1, (D0/P)R>dT, and h>gR, since V>=0. All terms cf
and dP are strictly positive even when optional coefficients vanish.

## Strengthened source comparison

Put u=x1(B0)-x1(A), XA=x2(A)>0, and Delta=x3(B0)-S=Y+T>0.
Subtracting actual resident equations gives

```
EB=ea*u-P*XA-n*Delta,
d*Delta=u+c*XA.
```

In particular u>0 and ea*u>EB. Let GA=g4(A). The row3 and row4
differences give the exact compensated identity

```
eh*GA+e*g3(A)-jh*EB
 = jh*XA+[e(hk+1)+jhn]*Delta+eg*u+ehm*u.
```

Its stronger form is

```
aeh*GA+ae*g3(A)-h(aj+m)*EB
 = a[jh*XA+[e(hk+1)+jhn]*Delta+eg*u]
   +mh[P*XA+n*Delta] > 0.
```

Since g3(A)<=0, define Jstar=j+m/a>0 to obtain
**e*GA>Jstar*EB**. Consequently GA>0 and row4 forces
VC=-g4(C)>0. The m/a term is essential: simply reusing the old
coefficient j would not give the needed terminal comparison.

## Actual terminal sign deductions

Face46 has positive species0 growth. Its numerator, over the positive
denominator K+g(cv+dplus), is

```
D0*K+gc*v+gP*dplus+h[a(cv+dplus)+bv]>0.
```

Also g0(44)=P*x0(45). Thus a physical face45 makes g0(44)>0;
it cannot coexist in a saturated selected terminal group with face44 or
face46. Face46 alone is impossible as well. The remaining alternatives are
terminal45 alone, or terminal44 with optional46.

For terminal45 put y=x3(C)-1. The literal equations give

```
P[x0(C)-1]=a-bv*y,
VC=ky-1-m-j[x0(C)-1],
GC=g1(C)=D0/P+(cv/P+dplus)*y.
```

If y<=0, then x0(C)-1>0 and VC<0, a contradiction. Hence y>0 and
GC>D0/P>dT. Here x1(C)=0.

For terminal44 with optional46, x0(C)=x4(C)=0. Put q=1-x1(C)
and y=x3(C)-1. The actual averaged resident equations imply

```
Ky=gq-h,
x2(C)-1=-e+v*y,
g0(C)=P+aq-bv*y.
```

Since g0(46)>0 and g0(C)<=0, face44 must have g0(44)<=0. At44,
q=1 and y44=(g-h)/K. Therefore P+a-bv*y44<=0 forces y44>0.
The formula

```
g0(C)=P+ah/g+(aK/g-bv)*y
```

has a positive intercept and a nonpositive value at the positive point y44,
so its slope is strictly negative. Its nonpositive value at C then forces
y>0. Thus q=(h+Ky)/g>h/g>R>0. In particular 0<=x1(C)<1.
The identity

```
b*GC+c*g0(C)=(b+ac)*q+c+b*dplus*y
```

and g0(C)<=0 give

```
GC>((b+ac)/b)*R>(D0/P)*R>dT.
```

The middle coefficient inequality is strict because
(b+ac)P-bD0=ac>0. We have proved GC>dT>0 in both alternatives,
so row1 forces ID=-g1(D)>0. We also have 0<=x1(C)<1 in both.

## The compensated terminal comparison

Put delta=z-y, X=x2(C)>0, W=x4(D)>0, C1=x1(C), and
Delta0=x0(D)-x0(C). Subtraction of actual terminal and face57 equations gives

```
K*delta=g*C1+hW>0,
GD=X+e*Delta0+v*delta,
VC=j*Delta0+m*C1-k*delta-W.
```

The new inhibitory input contributes a negative term to the old comparison:
j*GD-e*VC=jX+(jv+ek)delta+eW-em*C1. The strengthened coefficient
Jstar exactly compensates for it:

```
(aj+m)*GD-ae*VC
 = a[jX+(jv+ek)*delta+eW]+m[GD-ae*C1] > 0.
```

Indeed delta,X,W>0, GD>ea, and C1<1. This establishes
**Jstar*GD>e*VC**, also when m=0. Together with eGA>Jstar*EB,
it implies GA*GD>EB*VC.

## The second strict product and weight contradiction

The two fixed communities satisfy

```
x1(B0)=1-c-p+dY>0,
ID=c-1-dplus*z<c-1,
T*GB-UA*Y=T+Y>0.
```

Since GC>dT, Y>0, T>0 and dY>c+p-1>=c-1, it follows that

```
Y*GC>dT*Y>T*(c-1)>T*ID.
```

All relevant factors are positive, so this and TGB>UA*Y imply
GB*GC>UA*ID. If the four positive group weights are alpha,beta,gamma,omega,
rows4,5,1,2 of saturation require, respectively,

```
GA*alpha<=VC*gamma,
GB*beta<=UA*alpha,
GC*gamma<=ID*omega,
GD*omega<=EB*beta.
```

Multiplication contradicts the two strict pair products. This proves the
local exclusion for all 49 source/terminal families and all m,n,p>=0.

## Exact verification boundary

`averaged_extension.py` reconstructs determinants and resident equations
directly from the full changed matrix, verifies the compensated identities
over an integer polynomial ring, binds every sign and zero in each of the
eight canonical profiles, and requires every selected resident coordinate
to be positive. The local written sign proof above, an independent symbolic
reconstruction and guard audit, and complete regenerated roots with dual
solver replay are separate layers. No new Lean formalization is asserted.
