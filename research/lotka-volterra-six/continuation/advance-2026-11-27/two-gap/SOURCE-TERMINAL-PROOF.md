# Positive-source and negative-terminal two-gap transfer

Local theorem for canonical class `6e9518850:4c1418000`. Complete fresh-root
coverage and independent review are separate acceptance layers. Normalize
the positive full equilibrium to one and the diagonal to minus one. Use
zero-based species and binary support masks. The actual matrix is

```
B=[[-1,a,0,b,0,0],[-c,-1,0,0,0,0],[-d,m,-1,-f,0,0],
   [-g,0,h,-1,-i,-nu],[t,0,0,j,-1,-k],[0,0,0,0,l,-1]],
r=-B*1.
```

All fourteen magnitudes are strictly positive. The displayed-to-canonical
permutation is `(5,1,0,4,3,2)`. An occupied family contains13 and28, a
nonempty subset of56,58, and a nonempty subset of3,7,11 containing3 or11.
There are17 such families with at most six supports. Every occupied
resident and mixture mass is positive. No additional invasion-sign guard
is assumed. The assertion is that the weighted growth cannot be
componentwise nonpositive.

This combines the actual positive-source changes from the
[earlier transfer](../../finish-series-2026-11-27/optional-source/PROOF.md)
with the restored terminal comparison in the
[negative-terminal theorem](../../innovate-2026-11-27/two-gap/NEGATIVE-TERMINAL-PROOF.md).
The actual combined formulas and sign order are given below, so neither
signed containment nor a virtual equilibrium is used.

## Seven actual faces

Put

```
D0=1+ac, theta=b/D0, q=g+hd, Lb=1+hf,
D1=Lb+bq, D2=Lb+ij, B3=1+kl,
it=i+nu*l, D3=B3+it*j, D11=D0+bg,
I0=1+c, k1=1+k, D=l-1.
```

For13 define

```
X=(i+nu-h*m+a*q)/D1,
x=1-a+bX=1+delta, y=1-m-d*delta-fX,
F=c*delta-1, G=k1+jX+t*delta.
```

Its actual residents are `(x,y,1+X)`. For28 define

```
Y=(q-h*m+nu-i*k+i*t)/D2,
n=1+d-m-fY, w=k1-t+jY,
H=a-1-bY, J=1-l+lw.
```

Its residents are `(n,1+Y,w)`.
For56 define

```
z=[B3*(g-h)+(i+nu*l)*t]/D3,
w56=1+[j*(g-h)-t]/D3, v56=1-l+l*w56,
K=1-a+bz, M=fz-(1+d-m).
```

Its residents are `(1+z,w56,v56)`. Support58 adds resident1=`I0` and
leaves the terminal block unchanged.

For sources3 and7, put

```
As=1+f+(d+m*c)*theta,
Bv=h-i-nu-1-g*theta,
E=h*As-Bv=hf+i+nu+1+(q+h*m*c)*theta.
```

Source3 residents are `(1-theta,1+c*theta)`; source7 adds resident2=`As`.
For source11 define

```
s11=D0*(h-i-nu)/D11,
A11=1+f*s11+(d+m*c)*theta*s11.
```

Its actual residents are `(1-theta*s11,1+c*theta*s11,1-s11)`.
The source row4 losses are
`C3=j+t*theta-k1` and `C11=s11*j+t*theta*s11-k1`.
The complete growth table is

```
3:  (0,0,As,-Bv,-C3,-D)
7:  (0,0,0,E,-C3,-D)
11: (0,0,A11,0,-C11,-D)
13: (0,-F,0,0,G,-D)
28: (-H,I0,0,0,0,J)
56: (K,I0,-M,0,0,0)
58: (K+a*I0,0,-M+m*I0,0,0,0).
```

The respective principal determinants are
`D0,D0,D11,D1,D2,D3,D3`, all positive. The extra positive source entry
therefore changes the row2 rate at58; it is not omitted from the proof.

## Source compression and the necessary signs

Physical11 gives `D11*(1-s11)=-D0*Bv>0`, hence `Bv<0`. Row3 excludes
mixtures containing11 with either3 or7. For source3 with optional7,
row3 gives `Bv>=0` and `E*weight7<=Bv*weight3`. The identity
`E+Bv=h*As` implies that the row2 gain per unit total source mass is
at least `alpha=E/h`. For source11 alone use its exact `alpha=A11`.
Use `s=1,C=C3` in the first alternative and `s=s11,C=C11` in the second.

Row1 forces `F>0`, since28 has positive mass and growth `I0>0` there.
Consequently `delta>0`, `X=(a+delta)/b>0`, and `G>0`. The actual13
resident gives `y=1-m-d*delta-fX>0`, hence `m<1`. Row4 forces `C>0`.
Thus `s>0` and the source resident gives `0<theta*s<1`; in the11
alternative physical `1-s` also gives `s<1`. Hence `alpha>0` and
`h>i+nu` in either source mode.

Row2 forces `M>0`: otherwise both terminal row2 rates are nonnegative
and the source contribution is strictly positive. The actual residents
give

```
fK-bM=fx+b(y+dx)>0,
N=1+d-m-fX=y+dx>0,
f(z-X)=M+N>0.
```

Thus `K>0`, `V=z-X>0`, and `z>0`. Row0 forces `H>0`, even if only58
is selected. Consequently `Z=X-Y>0` because `H=bZ-x`. We retain

```
K=bV+x, H=bZ-x, K+H=b(Z+V), ZK-HV=x(Z+V)>0.
```

The source/middle identity
`j*(Y+s)=w+C+t*(1-theta*s)>0` proves `Y>-s` and
`a*I0-H=D0*(1+theta*Y)>0`.

Before changing any terminal mass, row5 has
`J*weight28<=D*(total_source_mass+weight13)`. If `D<=0`, the actual
middle resident `w>0` and `J=lw-D` would give `J>0`, contradicting
this inequality. Therefore `D>0`, with no prior assumption on `J`.

## The lower branch uses only rows0,1,2,4

Suppose `delta<=1`. Replace terminal58 mass by56 and decrease the28 mass
by `(a*I0/H)*weight58`. Row0 supplies a remaining28 mass at least
`K*total_terminal_mass/H>0`. This transformation preserves row0,
decreases row1 by the sign of `1-a*I0/H`, and additionally decreases
row2 by `m*I0*weight58`. Row4 is unchanged. We do not use row5 in this
branch, so a sign of `J` is unnecessary.

Put `W=X+s` and `R=delta+theta*s`. The actual source gain identity is

```
alpha=fW+(qR+W)/h+m*(1+c*theta*s)>fW.
```

For completeness, put `jp=j+t*theta` and `tau=a*t/D0`. The source
compensation `D0*delta-bX=aF` gives `C=s*jp-k1` and
`G=k1+jp*X+tau*F`. The exact positive identity

```
jp*(sG-CZ)=k1^2+jp*k1*X+C*w+C*t*(1+theta*Y)+s*jp*tau*F>0
```

implies `sG>CZ`, hence `bWG-CH=bXG+b*(sG-CZ)+Cx>0`. Since
`F=c*delta-1<I0`, the necessary row1 gap has the exact decomposition

```
P1=alpha*G*I0*(K+H)-F*C*H*M
  =(alpha-fW)*G*I0*(K+H)
   +f*(I0-F)*W*G*(K+H)
   +fF*[bWG*Z+V*(bWG-CH)]
   +FCH*(fV-M)>0.
```

Every summand is strictly positive, contradicting rows0,1,2,4.

## Upper branch and restored terminal comparison

Suppose `delta>=1`. Normalize

```
p=g/h, e=1/h, ri=i/h, mu=nu/h, r=ri+mu,
u=theta*s, us=1-u, R=delta+u, W=X+s, Delta=z-Y.
```

Set `Btail=Bv>=0` in the source3 alternative and `Btail=0` for11.
The exact changed source identities are

```
y=pR+e*(W+Btail),
r=m+(p+d)*delta+(e+f)*X=1-pu-e*(s+Btail),
alpha=fW+(p+d)*R+eW+m*(1+cu).
```

They imply `r>p*delta`, `N>pR`, `alpha>fW` and `alpha>pR`.
Also `R>1` and `pR<y<1`, so `p<1`. Define

```
A=1-p+ez>0,
B=N+fZ+e*Delta=n+e*Delta>0,
reff=ri+l*mu=r+D*mu,
L=reff-l*A, R0=r-A.
```

The actual middle rate is
`ri*(w-1)=p+d-m+mu-(e+f)*Y`. The actual terminal resident gives
`L=reff*v56>0`, also when only58 is occupied. Therefore the exact identities

```
B=A+r*(w-1)-mu*w=ri*w-R0,
L=l*R0-D*ri,
R0*J-D*B=w*L
```

give `R0=(L+D*ri)/l>0` and then `J>0`. There is no sign circularity:
`D` came from the actual row5 mixture, and `L` came from the actual
positive terminal population. Now the58 transformation also decreases
row5, and the reduced cone requires
`P5=alpha*G*J*K-D*H*M*(G+C)<=0`.

The source identity gives `0<R0=p*us-e*(s+z+Btail)<p*us`.
Since `delta*R-us^2=(delta-1)*(delta+1)+u*(delta+2-u)>0`,

```
rN>p^2*delta*R>p^2*us^2>R0^2,
N>pR>p*us>R0.
```

The replacement for the unavailable comparison `L<R0` is

```
reff*N-R0*L=(rN-R0^2)+D*[mu*(N-R0)+A*R0]>0.
```

The terminal/middle equation is
`kL=reff*j*Delta+B+mu*J>reff*j*Delta`. Because `f*Delta>N` and
`alpha>fW`, it follows that

```
alpha*k*L>alpha*reff*j*Delta>jW*reff*N>jW*R0*L.
```

Thus `alpha*k>jW*R0`. Also `alpha*delta>pR*delta>R0*R` because
`delta>=1>us`. Since `G+C=jW+tR`, we obtain
`alpha*G>R0*(G+C)`. Finally

```
P5=(alpha*G-R0*(G+C))*J*K
  +(R0*J-D*B)*(G+C)*K
  +D*(B-fZ)*(G+C)*K
  +Df*(ZK-HV)*(G+C)
  +DH*(fV-M)*(G+C)>0.
```

All factors are positive: in particular `R0J-DB=wL`, `B-fZ=N+e*Delta`,
`ZK-HV=x(Z+V)` and `fV-M=N`. This contradicts the necessary upper gap
and completes all17 source/terminal exclusions. The weak source invasion
`Btail=0` and branch interface `delta=1` are included.

## Verification scope

`source_terminal_core.py` reconstructs all seven principal determinants
and42 actual growth equations, and checks16 further concrete reduction
identities (65 total), followed by18 normalized identities. The dispatcher
requires exactly the stated canonical key, one of17 exact mapped families,
and every occupied resident positivity flag. It assumes no extra growth
guard. Full scanner coverage and independent review remain separate.
