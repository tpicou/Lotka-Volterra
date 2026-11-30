# Two local exclusions with all three optional interactions

This is an additive local proof, separate from the frozen w-only gates.
It makes no class-coverage or ODE permanence claim. Let a,b,c,d,e,f,g,h,i,j,k,l
be strictly positive and u,v,w be nonnegative. Use the literal matrix

```
M = [-1,a,u,0,-b,c; -d,-1,e,0,0,v; 0,0,-1,-f,0,g;
     0,0,h,-1,i,0; j,0,0,0,-1,0; -k,0,0,-l,-w,-1],
r = -M*1.
```

Select fixed faces27,57 and a nonempty terminal subset44,45,46. Either
select a nonempty source subset7,15,23 (caseI), or select exactly both
sources23,39 (caseII). Assume all selected faces are physical resident
equilibria and all selected masses are strictly positive. Then their
componentwise mean growth cannot be nonpositive. These are56 local support
families:49 in caseI and7 in caseII.

Normalize only within the actual source and terminal blocks, forming S,C
with their original positive total masses alpha,gamma. Let beta,eta>0 be
the masses of B=27,D=57. Define

```
GA=g4(S), US=-g5(S), EB=-g2(B), GB=g5(B),
GC=g1(C), VC=-g4(C), GD=g2(D), ID=-g1(D), Ec=g0(C).
```

A hypothetical saturated mean implies g3(S)<=0, Ec<=0 and

```
alpha GA<=gamma VC, eta GD<=beta EB,
gamma GC<=eta ID, beta GB<=alpha US.
```

All missing-growth signs below are derived from these rows.

## Constants and actual fixed faces

Set

```
P=1+ad, Q=P+bj, q=ae+u, K=1+ck, H=1+fh+ghl,
L=K(1+fh)+ghl, Lu=L+gku, theta=clh-u, Jw=k+ijl+jw,
N=bjH+cfhk+cijl+ck+fh+ghl+1,
Nuw=N+u[gk+ji(f+gl)]+jw[c(1+fh)+gu].
```

Theta has no assumed sign. The principal determinants on
7,15,23,39,27,44,45,46,57 are respectively

```
P, P(1+fh), Q, P+k[qg+c+av], Q, H, Lu, H, 1+bj+cJw.
```

All are strictly positive, including when some optional magnitudes vanish.
The correct fixed-face shift includes both optional intrinsic-growth terms:

```
p=(q+av+c)/Q>0,
B0=1-p, B4=1-jp, B3=1-h-ijp,
GB=1+(k+jw)p+l(1-B3)>0,
(1+bj+cJw)GD=Nuw+a(fij+gJw)>0.
```

Saturation therefore forces US,EB>0.

## First comparison and source bounds

In caseI, S5=0 and S2>0. The exact identities are

```
EB=f(B3-S3)-S2,
f*g3(S)=(1+fh)S2+EB+fi(S4-B4),
Pfi GA-Q EB=[fij q+Q(1+fh)]S2-Qf*g3(S)>0.
```

Thus S3<B3<1, S4<B4<1 and GA/EB>Q/(Pfi).

In caseII, S3=0 and q2=1+f-g=A23_2>0 because the actual physical
face23 is selected. Moreover S2=q2+gS5, and

```
g3(S)=hS2+B3+i(S4-B4),
Pfi GA-Q EB=[fij q+Q(1+fh)]q2
             +[fij(qg+c+av)+Qfhg]S5-Qf*g3(S)>0.
```

Thus again S4<B4<1 and GA/EB>Q/(Pfi). The nonnegative S5 term is
retained; q2>0 is not inferred from S2>0 alone. In both cases GA>0,
saturated row4 forces VC>0, and VC=j(1-C0)-1 implies C0<1.

## The repaired cross comparison in both cases

Set T=S0-C0, X=C2-S2, R=C3-S3, Z=C5-S5, V=S4>=0.
Rows2/3/5 are unchanged by u and v.

In caseI, Z=C5>0 and

```
(1+fh)X=fiV+gZ-f*g3(S)>0,
lR+Z-wV=1+k(1-C0)+l(1-S3)+w(1-S4)>0.
```

The last expression is strictly positive even when w=0. In caseII,
R=C3>0 and

```
hX=R+iV-g3(S)>0, gZ=X+fR>0,
HR=H+hg[k(1-C0)+w]-i,
hg(lR+Z-wV)=(1-V)HR+V[H+hgk(1-C0)]-g3(S)>0.
```

The strict first term uses V<1. No upper bound on E39_5 is assumed.
Thus X,Z>0 and the loss identity US=kT-lR+wV-Z gives US<kT, T>0
in either case. Actual row0/row1 differences give

```
aGC=PT+bV+(c+av)Z+qX-Ec>PT.
```

Consequently GC>0 and GC/US>P/(ak). Saturated row1 forces ID>0.

## Deriving theta>0 and the terminal comparison

Write t=D0-C0, x=C2>0, W=D4>0, Y=C1>=0. The actual terminal equations are

```
Ec=Kt+aY-theta*x+[b+c(li+w)]W,
GD=Hx-[i(f+gl)+gw]W-gkt, VC=jt-W.
```

Exact elimination gives

```
K(j*theta*GD-Lu*VC)=K*Nuw*W+jaKHY-jKHEc>0.
```

Because GD,VC,Lu>0, this forces theta>0. Only now may one divide by
theta, obtaining GD/VC>Lu/(j*theta). This is a derived condition, not a
gate hypothesis. The residual Y is retained, including terminal46.

## Final comparison and strict product

For t=D0-B0 and z=D5>0 the exact fixed-face identities are

```
GB=Jw*t+z, ID=dt-B1-vz,
aID=Qt-(c+av)z,
QGB-aJw*ID=[Q+(c+av)Jw]z>0.
```

Hence GB/ID>aJw/Q. All eight rates are now positive. The four saturated
rows give GA*GD*GC*GB/(EB*VC*US*ID)<=1, whereas the four strict comparisons give

```
GA*GD*GC*GB/(EB*VC*US*ID)
 > [Q/(Pfi)] [Lu/(j*theta)] [P/(ak)] [aJw/Q]
 = Lu*Jw/(fij*theta*k)>1.
```

The final inequality follows from

```
Lu*Jw-fij*theta*k
 = kL+ijl(1+fh+ck+ghl)+Ljw+uk(gJw+fij)>0.
```

Its base-only part is strictly positive, so nonnegative optional parameters
suffice. This proves both local theorems.

## Exact audit and scope

`verify.py` reconstructs all nine literal matrices with inverse/Cramer
agreement and resident-zero checks. It audits all source/terminal endpoint
identities, both source regimes, the terminal theta identity and the final
positive decomposition. Every positive polynomial has nonnegative
coefficients and a strictly positive base-only part; zero optional
parameters are allowed. The separate averages preserve these identities by
affinity in each block. False-identity controls detect missing optional and
terminal-resident terms.

This audit imports no coverage implementation. Canonical bindings, exact
selected masks, original positive row speeds and complete root discovery
must be authenticated separately before any class use. No current w-only
gate or prior public certificate is broadened by this research note.
