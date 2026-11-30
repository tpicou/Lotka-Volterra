# Two-gap source-feedback transfer, including30 and57

This is a local theorem for the exact key `7ae850808:a6800008`. Whole-class
acceptance still requires complete fresh root coverage and arithmetic replay.
The displayed matrix is the preceding two-gap matrix with the additional
positive entry `B[1,3]=m`. The displayed-to-canonical map is `(4,2,1,5,3,0)`.
All original twelve magnitudes are strictly positive. The 45 dispatched
families contain13 and28, source3 with optional7 or source11 (mixed11 with3/7
will be excluded), terminal56 and/or58, and optionally30 and57, with at most
six total supports. Every selected resident and mass is strictly positive.
The sole additional growth guard is `g1(13)<0`, denoted `F>0` below.

Use original two-gap notation except

```
b0=b+a*m, theta=b0/D0, D11=D0+b0*g,
F=c*delta-m*X-1=(b*c-m)*X-D0,
IY=1+c+m*Y, Iz=1+c+m*z.
```

The source0 and source1 residents are `1-theta*s` and
`1-m*s+c*theta*s`. Source3 uses `s=1`; source11 has
`s=D0*(h-i)/D11`. Source gains, `Bv`, `E`, `C`, and all normalized source
identities retain their old forms with this new physical `theta`. The13,
28 and56 resident formulas retain their original `X,Y,z,x,y,w,n` formulas;
only the missing row1 rates change to `-F,IY,Iz`. Support58 has additional
resident1=`Iz`, so its row0 rate is `K+a*Iz`. Support30 has the same
resident28 block plus resident1=`IY`; its missing rates are `a*IY-H` atrow0
and `J` atrow5. The helper reconstructs all nine actual faces independently
by their resident equations and principal determinants.

## Sign order and the new57 exclusion

Physical11 still implies `Bv<0`, so mixtures with3 or7 are impossible in
row3. Compress3(+7) as before. The explicit guard `F>0`, together with
`X=(i+a*q)/D1>0`, gives `b*c>m`, `delta>0` and `G>0`. Row4 forces `C>0`.
Consequently `s>0`, `0<theta*s<1`, `alpha>0`, and `h>i` in either source
mode. These deductions do not use any terminal57 sign.

Let `z57=x3(57)-1`, `x57=x0(57)` and `w57=x4(57)>0`. Its exact equations
give

```
x57=1-a+b*z57,
F57=(b*c-m)*z57-D0=-g1(57),
D0*(x57-1)-b0*z57=a*F57,
i-h=g*(x57-1)+z57+i*w57.
```

If `F57>=0`, then `b*c>m` gives `z57>0`; the third identity gives
`x57-1=theta*z57+a*F57/D0>0`. The fourth identity then contradicts `h>i`.
Thus `g1(57)>0`. Comparison with the actual13 residents gives

```
(1+g*b)*(X-z57)=h*y+i*w57>0,
g2(57)=y+(d*b+f)*(X-z57)>0.
```

Every other row of57 is resident and zero. Therefore deleting its mixture
mass only decreases componentwise growth; no SCC membership or virtual
physicality statement is needed. This handles57 before using the terminal
row2 loss to infer any other signs.

## Removing30 and58

The source identity
`j*(Y+s)=w+C+t*(1-theta*s)>0` implies `Y>-s`. In particular

```
IY=(1-m*s+c*theta*s)+c*(1-theta*s)+m*(Y+s)>0.
```

Row2 forces `M>0`; `f*K-b*M=f*x+b*(y+d*x)>0` gives `K>0`, and
`z>(1+d)/f>0` gives `Iz>0`. If `H<=0`, every row0 contribution is
nonnegative and the terminal contribution is strictly positive, which
contradicts saturation. Thus `H>0`. The unchanged identity
`f*i*k*J=D3*M+n*(B3*L_b+i*j)>0` gives `J>0`, and row5 gives `D>0`.

Now `a*IY-H=D0*(1+theta*Y)>0`. Denote the original28 and30 masses by
`gamma28,eta30`, and the terminal masses by `omega56,omega58`. Row0 implies

```
H*gamma28 >= (a*IY-H)*eta30+K*(omega56+omega58)+a*Iz*omega58.
```

Replace both terminal masses by56 mass `omega=omega56+omega58` and both
middle alternatives by28 mass

```
gamma=gamma28-(a*IY/H-1)*eta30-(a*Iz/H)*omega58.
```

Then `gamma>=K*omega/H>0`. Row0 is unchanged. The row1 change is
`-IY*(a*IY/H-1)*eta30+Iz*(1-a*IY/H)*omega58<=0`, and the row5 change is
`-J*(a*IY/H)*eta30-J*(a*Iz/H)*omega58<=0`. All other rows used in the cone
are unchanged. These transformations preserve enough actual positive
residents:30 shares the28 block, and58 shares the56 block.

## The two population branches

Normalize the source mass to1. The remaining cone is the old one except
for the changed row1 inequality:

```
omega>=alpha/M, gamma>=K*omega/H,
F*beta>=IY*gamma+Iz*omega, G*beta<=C,
J*gamma<=D*(1+beta).
```

Therefore its necessary gaps are

```
P1=alpha*G*(IY*K+Iz*H)-F*C*H*M<=0,
P5=alpha*G*J*K-D*H*M*(G+C)<=0.
```

Set `Gamma=1+c+m*(a-1)/b`. The exact identities

```
IY*K+Iz*H=Gamma*(K+H),
Gamma-F=2+2*a*m/b+(1-delta)*(c-m/b)
```

show `Gamma>F>0` whenever `delta<=1`, since `b*c>m`. The source
compensation is unchanged because `D0*delta-b0*X=a*F`. Hence the old
four-positive-summand row1 decomposition, with `Gamma` in place of `I0`,
gives `P1>0` on this branch.

When `delta>=1`, every normalized hypothesis of the prior row5 theorem
holds with the new `theta`: `y=p*R+e*(W+Btail)`,
`r=(p+d)*delta+(e+f)*X=1-p*u-e*(s+Btail)`,
`alpha=f*W+(p+d)*R+e*W`, and the actual terminal equations are unchanged.
That theorem gives `P5>0`. It does not use the row1 gain values `IY,Iz`.
Both branches contradict a necessary cone inequality. Weak source invasion
`Btail=0` and the interface `delta=1` remain included.

## Verification scope

The scratch helper `feedback_core.py` checks86 actual-face and reduction
identities (nine determinants and all54 growth rows included) and17 generic
normalized identities. Its dispatcher additionally checks the exact key,
one of45 exact mapped families, all selected resident flags, and the strict
`g1(13)<0` guard. An independent mathematical review and complete class
replay remain required before public classification.
