# Positive row-2 input from species 4 in the terminal60 family

Use the displayed terminal60 matrix of the downward k=0 proof with a new positive entry w in row 2, column 4. The normalized matrix and intrinsic rates are

```text
[-1 -a -b  0  0  0]
[ 0 -1  c  d  0  p]
[ e  0 -1  n  w  f]
[ 0 -g  0 -1  h -i]
[ j -m  0  0 -1  0]
[ 0  0  0  l  0 -1]       r = -B 1.
```

The base magnitudes a,b,c,d,e,f,g,h,i,j,l are strictly positive, w>0, and m,n,p≥0. The delivered gate binds m>0 and n=p=0 to the single class `5a190a618:580100010`, in displayed-to-canonical order (2,5,3,4,1,0). It requires positive residents of every occupied face. The sources are either face 15 alone or a nonempty subset of {7,23}. Each selected source 7 or 15 must have positive species-4 growth. Source 23 has resident species 4. The other blocks are fixed physical faces 27,57 and a nonempty terminal subset of {44,45,46} or {44,46,60}. This gate admits 44 displayed support families, each with a nonempty source and terminal block. Every weight in a selection is strictly positive.

Call the normalized source and terminal population averages A and C, face27 B0, and face57 D. Below B with an index denotes the physical B0 coordinates. For a group X, write g_i(X) for its mean growth, which equals its growth evaluated at the population mean because the growth function is affine. Thus every affine identity checked for the constituent faces holds on the mean. Write

```text
P=1+be, D0=P+ace, K=1+il, v=n+fl, dp=d+pl, H=cv+dp, M=aj+m,
Y=B3-1, z=D3-1, T=1-A3, R=1-A1, V=A4,
GA=g4(A), GB=g5(B0), GC=g1(C), GD=g2(D),
UA=-g5(A), EB=-g2(B0), VC=-g4(C), ID=-g1(D).
```

**Source bounds.** Suppose all six weighted mean growth rows are nonpositive. Cramer expansion from the new literal matrix gives Y,z>0, GB=1+lY>0, and GD>ae. The 34 resident coordinate numerators on the nine relevant faces match the positive-sign coordinates required by the selector guard. All nine determinants are strictly positive. Saturated rows 2 and 5 force EB,UA>0. Because the other three groups have resident row 3 or row 0, respectively, saturation gives g3(A)≤0 and g0(C)≤0. Since UA=lT−1, we have T>0 and lT>1.

The source equations are
```text
D0 R=(dP+cn)T+cf+Pp+cw(1−V),
h(1−V)−gR=i+T−g3(A).
```
For A=15 we have V=0, so the first identity gives R>0. For the other source sets both 7 and 23 omit species 3, and their individual deficits are positive. At 7, V=0 and T=1. At 23, residency of row 4 gives
```text
[D0+cw(ja+m)+wbj] R23 = dP+cn+cf+Pp+wbj(d+p)>0.
```
This identity follows by using c(A2−1)=d+p−R23 in the row 0 and row 4 equations. The mean deficit therefore satisfies R>0 in either source case. Physical row 1 gives R<1. The second source identity now gives V<1, h−gR≥i+T and the first gives D0 R>dPT.

**Compensation at the source.** Put u=B1−A1, X=A2>0 and Δ=B3−A3=Y+T>0. The new source guard gives GA≥0. Direct subtraction and compensation give
```text
EB+wGA = (ae+wM)u−(P+wjb)X−nΔ,
aeh GA+(ae+wM)g3(A)−Mh EB
   = h(aj+mP)X+(ae+wM+Mhn)Δ+(ae+wM)g u.
```
Since EB>0, the first equation forces u>0. Every term of the second equation's right-hand side is then positive. Thus ae GA>M EB, and saturated row 4 requires VC>0. The selector sign on GA is used before deriving this stronger statement.

**Compensation at the terminal.** Set W=D4−C4, y=C3−1, δ=z−y, C1=x1(C). At 44,45,46 the difference equals D4>0. At 60 it equals j(1+a+b)>0. Hence W>0 for the actual mean. Similarly Kδ=gC1+hW>0. Only face 46 may have nonzero C1. Its deficit satisfies (K+gH)q46=hH+Kc(e+w)>0. Positive residents then give 0≤C1<1. Row subtraction yields
```text
M GD−ae VC = a[j C2+jvδ+(e+jw)W]+m[GD−ae C1]>0.
```
All four factors in the source and terminal comparisons are positive. Thus GA GD>EB VC.

**Second product.** The literal matrix gives g0(46)>0 and g0(44)=P x0(45). If 45 is occupied, 60 is outside the selection and a physical 45 makes g0(44)>0. Since g0(C)≤0, 45 must therefore be the sole terminal. It has
```text
P(C0−1)=a+bw−bvy,   VC=−1−m−j(C0−1),
P GC=D0−cw+(cv+P dp)y.
```
VC>0 forces C0−1<0. Thus vy>w+a/b and y>0, giving GC>D0/P>dT.

In every other permitted selection C0=0. Put q=1−C1>0. The exact terminal equations are
```text
Ky=gq+h(C4−1),
g0(C)=P+aq−bvy+bw(1−C4),
b GC+c g0(C)=(b+ac)q+c+b dp y.
```
If C4>1 the first equation gives y>0. If C4≤1 the second and g0(C)≤0 give y>0. The third then gives GC>0. Saturated row 1 forces ID>0, and ID=c−1−dp z gives c>1. At face27,
```text
EB=f−1−e(B0−1)−nY−w(B4−1).
```
Here B0 denotes the species-0 coordinate of face27 in this equation. Positivity of EB,B0,B4 implies e+w+f>1. Define E=c(e+w+f)+p−R>0. The actual face46 deficit obeys
```text
(K+gH)(q46−R)
   =(h−gR−i−T)H+i(cn+d+lE)+T(cn+d)+(lT−1)(cf+p)+E>0.
```
The deficits of 44 and 60 equal one, so q>R on the actual terminal average. Its last row identity then gives b GC>(b+ac)R. Since (b+ac)P−bD0=ac>0 and D0 R>dPT, this gives GC>dT.

In either terminal branch GC>dT and ID>0. The physical coordinate B1=1−c−p+dY implies dY>c+p−1≥c−1>ID. Consequently Y GC>T ID, and T GB−UA Y=T+Y>0 gives GB GC>UA ID. For positive masses α,β,γ,ω of A,B0,C,D the four saturated rows require α GA≤γ VC, β GB≤α UA, γ GC≤ω ID and ω GD≤β EB. Multiplication contradicts the two strict products. Independent positive growth-row normalization factors cancel row by row.

The exact audit rebuilds the displayed matrix, determinants, Cramer coordinates, bordered resident identities and all compensated source and terminal expressions. It runs over an integer polynomial ring, with n,p present symbolically. The gate binds the displayed class and the actual data required above. Whole-class coverage uses a separate fresh scanner and solver replay.
