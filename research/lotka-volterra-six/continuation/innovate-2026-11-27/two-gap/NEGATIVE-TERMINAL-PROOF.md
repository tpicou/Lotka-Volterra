# Negative terminal input in the two-gap family

This is a local proof, pending independent review and complete root replay.
The literal matrix is

```
B=[[-1,a,0,b,0,0],[-c,-1,0,m,0,0],[-d,0,-1,-f,0,0],
   [-g,0,h,-1,-i,-nu],[t,0,0,j,-1,-k],[0,0,0,0,l,-1]],
r=-B*1.
```

All twelve original magnitudes are positive, `nu>0`, and `m>=0`. The
`m=0` and `m>0` profiles are respectively the canonical classes
`6ea518420:4c2418000` and `6eb928420:63828000`. Take one of the same
45 source/middle/terminal families in [FEEDBACK-PROOF.md](FEEDBACK-PROOF.md),
with all selected residents and masses positive, and the strict guard
`g1(13)<0`. The assertion is that a componentwise nonpositive weighted
growth vector cannot exist. All new identities below are exact rational
identities on the actual faces.

## Actual changed face formulas

Use the notation defined in [PROOF-REFERENCES.md](PROOF-REFERENCES.md),
[FEEDBACK-PROOF.md](FEEDBACK-PROOF.md), and the
[base two-gap theorem](../../finish-series-2026-11-27/two-gap/TWO-GAP-PROOF.md).
The changed quantities are

```
b0=b+a*m, theta=b0/D0, D11=D0+b0*g,
Bv=h-i-nu-1-g*theta, E=hf+i+nu+1+q*theta,
s11=D0*(h-i-nu)/D11,
X=(i+nu+a*q)/D1, x=1-a+b*X=1+delta,
y=1+d-d*x-f*X,
F=c*delta-m*X-1=(bc-m)*X-D0, G=1+k+j*X+t*delta,
Y=(q+nu-i*k+i*t)/D2,
n=1+d-f*Y, w=1+k-t+j*Y,
H=a-1-b*Y, J=1-l+l*w,
it=i+nu*l, D3=B3+it*j,
z=[B3*(g-h)+it*t]/D3,
w56=1+[j*(g-h)-t]/D3, v56=1-l+l*w56,
K=1-a+b*z, M=f*z-(1+d),
IY=1+c+m*Y, Iz=1+c+m*z, D=l-1.
```

Source3 residents are `1-theta,1-m+c*theta`; source7 adds
`As=1+f+d*theta`. Source11 residents are
`1-theta*s11,1-m*s11+c*theta*s11,1-s11`, with growth
`A11=1+f*s11+d*theta*s11` in row2. Its physical row3 identity is
`D11*(1-s11)=-D0*Bv`. The source row4 loss is
`C=s*j+t*theta*s-1-k`. Compress sources3(+7) using `s=1,alpha=E/h`,
and use `s=s11,alpha=A11` for source11 alone.

The resident blocks at13,28,56 are respectively
`(x,y,1+X)`, `(n,1+Y,w)`, `(1+z,w56,v56)`.
Support30 adds resident1=`IY` to28; support58 adds resident1=`Iz` to56.
Their growth rows are exactly the feedback table with these changed
quantities. In particular,30 has row0=`a*IY-H`, row5=`J`, and58 has
row0=`K+a*Iz`, row2=`-M`.

For57, put

```
D57=D3+b*(B3*g+it*t),
zeta=[B3*(g*a-h)+it*a*t]/D57,
x57=1-a+b*zeta,
w57=1+[j*(g*a-h)-t*(a+b*h)]/D57,
v57=1-l+l*w57,
F57=(bc-m)*zeta-D0=-g1(57).
```

The nine principal determinants are positive, including at `m=0`.

## Source signs and removal of57

As in the feedback proof, physical11 excludes mixtures with3 or7 in row3.
Otherwise source3 gives `Bv>=0`, or source11 is used alone. The strict guard
gives `F>0`, hence `bc>m`, `delta>0`, `G>0`. Row4 forces `C>0`.
Consequently `s>0`, `0<theta*s<1`, `alpha>0`, and `h>i+nu`.

If57 is occupied, its actual equations give

```
D0*(x57-1)-b0*zeta=a*F57,
i+nu-h=g*(x57-1)+zeta+i*w57+nu*v57.
```

If `F57>=0`, then `zeta>0` and `x57-1>0`, contradicting `h>i+nu`.
Thus `g1(57)>0`. Also

```
(1+gb)*(X-zeta)=h*y+i*w57+nu*v57>0,
g2(57)=y+(db+f)*(X-zeta)>0.
```

Deleting the57 mass decreases both missing growth rows and leaves all
other rows unchanged. This does not require an unproved sign of `J`.

The unchanged source/middle identity
`j*(Y+s)=w+C+t*(1-theta*s)>0` gives `Y>-s`, and physical source1 gives
`IY=(1-m*s+c*theta*s)+c*(1-theta*s)+m*(Y+s)>0`.
Row2 forces `M>0`; `fK-bM=fx+b(y+dx)>0` gives `K>0`, and `z>0` gives
`Iz>0`. Row0 now forces `H>0`, since its other contributions, including30
and58 if present, would be nonnegative if `H<=0`.
Put `Z=X-Y>0`, `V=z-X>0`, and `N=1+d-fX=y+dx>0`. We have
`H=bZ-x`, `K=bV+x`, `fV-M=N`, and `K+H=b(Z+V)`.

## Lower branch: delta<=1 needs no sign of J

The joint30/58 mass transformation from the feedback proof preserves row0
and decreases row1, because `a*IY-H=D0*(1+theta*Y)>0`; its new28 mass is
at least `K*omega/H>0`. Rows2 and4 are unchanged. **At this stage retain
only rows0,1,2,4. No sign or monotonicity assertion about row5 is used.**

With `Gamma=1+c+m(a-1)/b`, the identities

```
IY*K+Iz*H=Gamma*(K+H),
Gamma-F=2+2am/b+(1-delta)*(c-m/b)>0
```

remain valid. The exact source compensation
`D0*delta-b0*X=a*F` also remains valid. Therefore the same four positive
summands as in the feedback proof give
`alpha*G*(IY*K+Iz*H)-F*C*H*M>0`, contradicting rows0,1,2,4.
The remainder of the proof may consequently assume `delta>=1`.

## Upper branch: recover the row5 signs from actual populations

Work with the original mixture after deleting57, before transforming30/58.
Its row5 inequality has the form

```
J*(gamma28+eta30) <= D*(source_mass+beta13).
```

All displayed masses are positive except the optional30 mass, which may be
zero. Since `J=l*w-D` and the actual middle resident `w>0`, the alternative
`D<=0` would give `J>0` and contradict this inequality. Thus `D>0` and
`l>1`, independently of the sign of `J`.

Normalize

```
p=g/h, e=1/h, ri=i/h, mu=nu/h, r=ri+mu,
u=theta*s, us=1-u, R=delta+u, W=X+s, Delta=z-Y.
```

Use `Btail=Bv>=0` for source3 and `Btail=0` for11. The unchanged actual
source identities are

```
y=p*R+e*(W+Btail),
r=(p+d)*delta+(e+f)*X=1-p*u-e*(s+Btail),
alpha=f*W+(p+d)*R+e*W,
G+C=j*W+t*R.
```

Hence `r>p*delta`, `N>p*R`, `alpha>f*W`, `alpha>p*R`. Since
`delta>=1` and `0<u<1`, we have `R>1`. Also `y<1`, so `p*R<1`, and
therefore `p<1`.

Define the actual normalized terminal quantities

```
A=1-p+e*z>0,
B=N+f*Z+e*Delta=n+e*Delta>0,
reff=ri+l*mu=r+D*mu,
L=reff-l*A,
R0=r-A.
```

The terminal population equation gives
`L=reff*v56>0`. This uses the actual positive terminal resident, including
when only58 is occupied, and does not use `J>0`. The exact identities are

```
B=A+r*(w-1)-mu*w=ri*w-R0,
L=l*R0-D*ri,
R0*J-D*B=w*L.
```

The first two signs imply `R0=(L+D*ri)/l>0`. The last identity now gives
`R0*J=D*B+w*L>0`, proving `J>0` without assuming `ik>nu`.
Thus the30/58 transformation now also decreases row5, and the transformed
cone must satisfy the same necessary row5 gap `P5<=0`.

## The restored strict product comparison

The source identity yields
`R0=p*us-e*(s+z+Btail)<p*us`.
The original square comparison remains strict:

```
delta*R-us^2=(delta-1)*(delta+1)+u*(delta+2-u)>0,
r*N>p^2*delta*R>p^2*us^2>R0^2.
```

Moreover `R>us`, so `N>p*R>p*us>R0`. The old comparison `L<R0` need not
hold and is not used. Instead the exact replacement is

```
reff*N-R0*L=(r*N-R0^2)+D*[mu*(N-R0)+A*R0]>0.
```

The actual terminal/middle identity is

```
k*L=reff*j*Delta+B+mu*J>reff*j*Delta.
```

Since `f*Delta>N` and `alpha>f*W`, it follows that

```
alpha*k*L > alpha*reff*j*Delta
          > j*W*reff*N > j*W*R0*L.
```

Division by `L>0` gives `alpha*k>j*W*R0`. Also
`alpha*delta>p*R*delta>R0*R`, because `delta>=1>us`.
Together with `G=1+k+jX+t*delta`, these give
`alpha*G>R0*(jW+tR)=R0*(G+C)`.

All factors in the original five-term identity now have proved signs:

```
P5=(alpha*G-R0*(G+C))*J*K
  +(R0*J-D*B)*(G+C)*K
  +D*(B-f*Z)*(G+C)*K
  +D*f*(Z*K-H*V)*(G+C)
  +D*H*(f*V-M)*(G+C)>0.
```

Here `R0*J-D*B=w*L>0`, `B-fZ=N+e*Delta>0`,
`ZK-HV=x(Z+V)>0`, and `fV-M=N>0`. This contradicts the necessary row5
gap and completes the upper branch. The proof includes `Btail=0`,
`delta=1`, and `m=0`. It does not replace actual populations by independent
virtual variables.
