# Two further positive inputs in the row-five family

This is a local cone theorem. Complete class coverage, independent review, and
public promotion are separate requirements. Normalize a positive full
equilibrium to one and the six negative diagonal coefficients to minus one.
Use zero-based species and binary support masks. The matrix is

```
B = [-1, a,  0, b,  0, ell;
     -c,-1,  0, p,  q, t;
     -d, 0, -1,-f,  0, 0;
     -g, 0,  h,-1, -i,-m;
      0, 0,  0, j, -1,-k;
      0, 0,  0, 0,  l,-1],       r=-B*1.
```

The coefficients a,b,c,f,g,h,i,j,k,l are positive; d,t,ell,m,p,q are
nonnegative. An occupied family contains 13 and 28, a nonempty subset of
56,58, and a nonempty subset of 3,7,11 containing 3 or 11. Every occupied
community has strictly positive resident populations. The assertion is that
no strictly positive weighting of all occupied growth vectors is
nonpositive in every row. There are seventeen such families of at most six
supports. No invasion-sign guard is needed. All zero optional coefficients
are included.

## Actual populations and growth rows

Put

```
D0=1+ac, Q=g+hd, L=1+hf, D1=L+bQ, D2=L+ij,
B3=1+kl, D3=B3+ij+mlj, D11=D0+g(b+ap),
R0=1+c-t-q, C=j-k-1, D=l-1.
```

All displayed principal determinants D0,D1,D2,D3,D11 are positive, including
on optional-zero boundaries. At 13 write the populations as (x,y,1+X), where

```
X=(i+m+(a+ell)Q)/D1 > 0,
x=1-a-ell+bX > 0, y=1+d-dx-fX > 0,
F=cx-R0-pX, G=1+k+jX > 0.
```

At 28 and the common terminal block put

```
Y=(Q+m-ik)/D2, H=a+ell-1-bY,
x4=1+k+jY > 0, J=1+kl+ljY,
I28=R0+pY+q*x4,
z=B3(g-h)/D3, v=1+lj(g-h)/D3 > 0,
w=1+j(g-h)/D3 > 0,
K=1-a+bz+ell(v-1), M=fz-(1+d),
IT=R0+pz+q*w+t*v.
```

The resident populations at 28 are (1+d-fY,1+Y,x4); at 56 they are
(1+z,w,v). Community 58 adds species1 with population IT, leaving the other
three populations unchanged.

For sources 3 and 7 define

```
theta=(b+ell+a(t+p+q))/D0, u=1-theta>0,
r1=R0-p-cu>0, A=1+f+d*theta>0,
Bv=h-i-m-1-g*theta, E=hA-Bv=1+hf+i+m+Q*theta>0.
```

Source3 populations are (u,r1); source7 additionally has population A on
species2. For source11 define

```
sigma=[D0(h-i-m)-g(ell+a(t+q))]/D11,
theta11=[(b+ap)(h-i-m)+ell+a(t+q)]/D11,
u11=1-theta11>0, r11=R0-p*sigma-c*u11>0,
A11=1+f*sigma+d*theta11, C11=j*sigma-k-1.
```

Its resident populations are (u11,r11,1-sigma). The complete growth table is

|Support|row0|row1|row2|row3|row4|row5|
|---|---|---|---|---|---|---|
|3|0|0|A|-Bv|-C|-D|
|7|0|0|0|E|-C|-D|
|11|0|0|A11|0|-C11|-D|
|13|0|-F|0|0|G|-D|
|28|-H|I28|0|0|0|J|
|56|K|IT|-M|0|0|0|
|58|K+aIT|0|-M|0|0|0|

`row_one_extension.py` reconstructs seven determinants and all forty-two
growth equations directly from B, then verifies twenty-five reduction
identities by exact integer-polynomial arithmetic (74 identities total).

## The necessary signs, in a noncircular order

Assume a positive saturated weighting exists. Physical source11 gives
`D11(1-sigma)=-D0*Bv>0`. Thus Bv<0, and row3 excludes any occupied family
containing both 11 and either 3 or 7. It remains to consider source3 with
optional7, or source11 alone.

For source3, row3 gives Bv>=0. Therefore h>i+m. Row4 gives C>0. For source11,
row4 gives C11>0 and hence sigma>0; physical residency gives sigma<1. The
identities

```
D0*theta11=(b+ap)*sigma+ell+a(t+q),
h-i-m=g*theta11+sigma
```

give theta11>0, h>i+m, and A11>0. In both alternatives the positive source
growth in row2 forces M>0. This deduction precedes any use of row1. It gives
z>0, g>h and Q>=g>h>i+m. Also R0>0: at source3,
`R0=r1+cu+p`, and at source11, `R0=r11+c*u11+p*sigma`. Consequently IT>0.

I28 is positive too, but its source11 proof requires the actual population
identity rather than a sign assumption on Y. For source3,

```
I28=r1+cu+p(1+Y)+q*x4 > 0
```

because 1+Y and x4 are physical populations. For source11 the exact identity

```
D2*(sigma+Y)=h*A11+Q*u11+i*C11 > 0
```

proves sigma+Y>0. Hence

```
I28=r11+c*u11+p(sigma+Y)+q*x4 > 0.
```

Row1 now forces F>0 because 28 has positive weight. The identities

```
c(x-u)-F=r1+p(1+X)>0,
c(x-u11)-F=r11+p(sigma+X)>0
```

then give x>u or x>u11 respectively. These two new positive-input comparisons
are the only change needed in the source part of the prior row-five proof.

## Resident comparisons and the strict product gap

The equations at 13 and the terminal block give

```
f(z-X)=M+y+dx>0,
K=x+b(z-X)+ell*v>0,
fK-bM=fx+by+bdx+f*ell*v>0.
```

Row0 therefore forces H>0. Put Z=X-Y. Since H=bZ-x, we have Z>0 and H<bZ.
First establish J>0 by

```
D2*J=B3*L+ij+lj(Q+m)>0.
```

Row5 now forces D>0. The remaining two identities are

```
iG-D2*Z=Qx>0,
D2*J-ijD=B3*L+2ij+lj(Q+m-i)>0.
```

Every term asserted positive has already been justified. Thus

```
i(GJ-DjZ)=Z(D2*J-ijD)+QxJ>0,
fGJK > DjHM.
```

For the last inequality, multiply GJ>DjZ by fK>bM and use bZ>H,
with D,j,M positive. No zero optional coefficient removes the strict terms.

The exact source comparisons are

```
E-hf(1+X)=Q(x-u)+1+X>0,
A11-f(sigma+X)=y+d(x-u11)>0,
G+C=j(1+X), G+C11=j(sigma+X).
```

## Eliminate the positive weights

For source3 normalize its weight to one; let eta>=0 be the optional source7
weight, beta,gamma>0 the weights at 13,28, and omega>0 the sum of terminal
weights. Row0's extra term aIT at 58 is nonnegative, so saturation implies

```
A<=M*omega, K*omega<=H*gamma,
J*gamma<=D*(1+eta+beta), G*beta<=C*(1+eta),
E*eta<=Bv, E+Bv=hA.
```

Hence E(1+eta)<=hA, and substitution gives

```
E*G*J*K <= D*h*H*M*(G+C)=D*h*H*M*j*(1+X).
```

This contradicts `fGJK>DjHM` and `E>hf(1+X)`.

For source11 alone normalize its weight to one. The same rows give

```
A11*G*J*K <= D*H*M*(G+C11)=D*H*M*j*(sigma+X),
```

contradicting `fGJK>DjHM` and `A11>f(sigma+X)`. This proves the local assertion
for every listed source/terminal choice.

The theorem permits all 64 zero/positive choices of d,t,ell,m,p,q. That number
is a template count, not a claim of 64 new global classifications. Exact
canonical binding and complete fresh-root coverage determine which previously
open classes can be closed.
