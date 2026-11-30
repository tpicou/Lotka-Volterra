# Terminal60 with the inhibitory coefficient k equal to zero

In the normalized terminal60 matrix set the entry in row 4, column 3 to
zero. The other base magnitudes are positive. The three gates below have
positive m and at least one of n,p positive. The proof allows all three
optional magnitudes m,n,p to be nonnegative.

```text
[-1 -a -b  0  0  0]
[ 0 -1  c  d  0  p]
[ e  0 -1  n  0  f]
[ 0 -g  0 -1  h -i]
[ j -m  0  0 -1  0]
[ 0  0  0  l  0 -1]
```

Let A be the actual normalized average of the occupied source faces from
{7,15,23}, B the physical face 27, D the physical face 57 and C the actual
normalized terminal average. The occupied terminals form a nonempty subset
of {44,45,46} or {44,46,60}. Each of the four groups has positive mass.
We prove that their growth cannot sum to a vector nonpositive in every row.
Growth is affine in population, so every affine identity verified on each
member also holds for the corresponding group average. Independent positive
row multipliers from normalization cancel from each saturated row separately.

Use the notation of the [averaged argument](../../advance-2026-11-27/AVERAGED-EXTENSION.md)
and the [extra-face argument](../../faces-2026-11-28/extra60-closure/EXTRA60-PROOF.md).
Write P=1+be, D0=P+ace, K=1+il, v=n+fl, dp=d+pl, H=cv+dp.
Let Y=B3−1, z=D3−1, T=1−A3 and R=1−A1. Use GA=g4(A),
GB=g5(B), GC=g1(C), GD=g2(D) for gains, and UA=−g5(A),
EB=−g2(B), VC=−g4(C), ID=−g1(D) for losses. The nine actual face
determinants have positive constant terms and nonnegative coefficients.
For each of their 34 residents the Cramer population numerator equals
the growth numerator of that species on its one-resident deletion.
The gate's strict sign on that numerator therefore implies physicality.

**Source.** Directly Y,z>0, GB=1+lY>0 and GD=1+e(a+b)+vz>ae.
Rows 5 and 2 of saturation force UA,EB>0. Rows 3 and 0 give
g3(A)≤0 and g0(C)≤0 because all the other groups occupy those rows.
Then UA=lT−1, so lT>1. The source equation
D0 R=(dP+cn)T+cf+Pp gives dPT<D0 R, and positivity of A1 gives R<1.
The row 3 identity gives h−gR=i+T−g3(A)+hA4≥i+T.
Set u=B1−A1 and Δ=B3−A3=Y+T>0. From
EB=aeu−P A2−nΔ and A2>0 we get u>0. The strengthened source identity is

```text
ae[h GA+g3(A)]−h(aj+m)EB
  = a[jh A2+(e+jhn)Δ+eg u]+mh[P A2+nΔ] > 0.
```

Consequently ae GA>(aj+m)EB and GA>0. Saturated row 4 now forces VC>0.

**Terminal populations.** Put y=C3−1, δ=z−y, W=D4−C4 and C1=x1(C).
For faces 44,45,46 the population difference W equals D4>0. At 60,
where the missing interaction matters, W=j(1+a+b)>0. Thus W>0 on the
actual average and Kδ=gC1+hW>0. Only face 46 may have a nonzero C1.
Its deficit satisfies (K+gH)(1−x1(46))=hH+Kce>0, so 0≤C1<1.
With C2>0 the exact identity

```text
(aj+m)GD−ae VC = a[j C2+jvδ+eW]+m[GD−ae C1] > 0
```

implies EB VC<GA GD by the source comparison. The summand jvδ stays
strict because f,l and j are positive. The actual W term accounts for the
resident species 4 at face 60.

**Terminal gain.** If 45 is occupied the theorem's scope allows only
44 and 46 alongside it. A physical 45 has g0(44)=P x0(45)>0,
g0(46)>0 holds identically, and g0(45)=0. Hence saturation forces
45 alone. Its equations are P(C0−1)=a−bvy and
VC=−1−m−j(C0−1). If y≤0, the right side for VC is negative.
Thus y>0, and P GC=D0+(cv+P dp)y implies GC>D0/P>dT.

In every other permitted case the terminals lie in {44,46,60} and C0=0.
Put q=1−C1>0. Then g0(C)=P+aq−bvy≤0 forces y>0, and
b GC+c g0(C)=(b+ac)q+c+b dp y implies GC>0.
Saturated row 1 now gives ID>0. As ID=c−1−dp z, we get c>1.
From EB=f−1−e(B0−1)−nY>0 and the positive coordinate B0=x0(27)
we get e+f>1. Thus E=c(e+f)+p−R>0. With q46=1−x1(46),

```text
(K+gH)(q46−R) = (h−gR−i−T)H+i(cn+d+lE)
                  +T(cn+d)+(lT−1)(cf+p)+E > 0.
```

The deficits on 44 and 60 equal one, so the actual average q exceeds R.
The row identity above gives b GC>(b+ac)R. Together with
(b+ac)P−bD0=ac>0 and dPT<D0 R this gives GC>dT.

**Contradiction.** In both terminal cases GC>dT>0, and saturated row 1
forces ID>0. The physical coordinate B1=1−c−p+dY>0 gives
dY>c+p−1≥c−1>ID. Hence Y GC>T ID. Since T GB−UA Y=T+Y>0
we obtain GB GC>UA ID. For positive masses α,β,γ,ω of A,B,C,D
the four saturated rows require

```text
α GA ≤ γ VC,    β GB ≤ α UA,    γ GC ≤ ω ID,    ω GD ≤ β EB.
```

Multiplying contradicts the two strict products. This proves the local
exclusion for the 77 support selections in the union of the two scopes.
The exact replay reconstructs the faces with k set to zero
before taking any determinants. It checks the signs, the bordered resident
identities and the polynomial identities used above.
