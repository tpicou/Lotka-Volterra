# A new local exclusion for terminal60

The added terminal60 community does not invalidate the two-product argument
when the terminal alternatives are **44, 46 and 60**. The missing ingredient
was a stronger use of the actual face27 loss: it forces **e+f>1**. Together
with the actual face57 loss, this proves **q46>R**, including the previously
unresolved branch R>ce.

This is a local result. It does not settle any of the four open m>0 sign
classes: terminal45 mixed with60, community41, the densest profile's other
components, and full fresh-root coverage remain separate. Public classifier
gates and class counts are unchanged.

## Literal matrix and exact scope

Use the matrix and coefficient convention in the
[averaged-extension proof](../../advance-2026-11-27/AVERAGED-EXTENSION.md):

```
B=[-1,-a,-b, 0, 0, 0;
    0,-1, c, d, 0, p;
    e, 0,-1, n, 0, f;
    0,-g, 0,-1, h,-i;
    j,-m, 0,-k,-1, 0;
    0, 0, 0, l, 0,-1],       r=-B*1.
```

Here a,...,l>0 and m,n,p>=0. Face masks and species numbers are in the
zero-based displayed coordinates. A physical face has positive coordinates
exactly on its indicated support and zero coordinates elsewhere; its
resident growth rates vanish. Let A be any normalized average of selected
physical sources {7,15,23}, B0 be physical27, D be physical57, and C be any
normalized average of selected physical terminals {44,46,60}. The four block
masses alpha,beta,gamma,omega are positive. The claim is that the six weighted
growth rows cannot all be nonpositive.

There are seven nonempty source selections and seven nonempty terminal
selections, hence 49 local families in this statement. Of these, **28 contain
60 and are additional to the original 49-family local exclusion**. This count
is of local support selections, not sign classes, roots or global certificates.

Write

```
P=1+be, D0=P+ace, K=1+il, v=n+fl, dp=d+pl,
Y=x3(B0)-1, z=x3(D)-1, T=1-x3(A), R=1-x1(A),
GB=g5(B0), GD=g2(D), EB=-g2(B0), UA=-g5(A),
GA=g4(A), VC=-g4(C), GC=g1(C), ID=-g1(D).
```

The old source identities still apply verbatim. Literal face27 and57
equations give Y,z>0, GB>0 and GD>ae. Saturation in rows5 and2 gives UA,EB>0;
rows3 and0 give g3(A)<=0 and g0(C)<=0. Source residency then gives

```
T>0, 0<R<1, lT>1, dPT<D0R, h-gR >= i+T,
GA>0, (aj+m)EB<aeGA.
```

The last strict comparison follows from the same exact compensated source
identity as before. Saturation in row4 consequently gives VC>0.

## First product: retain the terminal population

The added face has

```
(K+hk)y60 = g+h(m-j),       x4(60)=1-j+m-ky60.
```

Face57 gives `(K+hk)z=g+h(j(a+b)+m)` and
`W57=x4(57)=1+j(a+b)+m-kz`. Subtraction yields the strict identities

```
(K+hk)(z-y60) = hj(1+a+b) > 0,
(K+hk)(W57-x4(60)) = Kj(1+a+b) > 0.
```

For terminals44/45/46, x4=0, so the population difference is W57>0.
Consequently, for any normalized physical terminal average from
{44,45,46,60}, put `Wdiff=W57-x4(C)>0`, `delta=z-(x3(C)-1)`,
`X=x2(C)>0`, `C1=x1(C)` and `Delta0=x0(D)-x0(C)`. Actual row subtraction gives

```
K delta = g C1+h Wdiff > 0,
GD = X+e Delta0+v delta,
VC = j Delta0+m C1-k delta-Wdiff.
```

Also 0<=C1<1. Only face46 has nonzero x1, and its deficit satisfies

```
(K+g(cv+dp))q46 = h(cv+dp)+Kce > 0,   q46=1-x1(46).
```

Thus the strengthened terminal identity becomes

```
(aj+m)GD-aeVC
 = a[jX+(jv+ek)delta+e Wdiff] + m[GD-ae C1] > 0.
```

This is valid with terminal60 because it uses Wdiff, not W57. It combines
with the source comparison to give `EB VC < GA GD`. The first product alone
extends to 105 local source/terminal selections (56 contain60); the second
product below is proved only for the stated {44,46,60} terminal group.

## Second product: a positive remainder for q46-R

Every terminal in {44,46,60} has x0=0. Put `q=1-x1(C)>0` and
`y=x3(C)-1`. Their actual resident equations give

```
g0(C)=P+aq-bvy,
bGC+c g0(C)=(b+ac)q+c+b dp y.
```

The first equation and g0(C)<=0 imply y>0. The second therefore implies
GC>0. **Only now** does saturated row1 give ID>0. Since
`ID=c-1-dp z`, this forces c>1. This order avoids assuming the second product
in order to establish its own hypotheses.

The actual face27 loss is

```
EB=f-1-e(x0(B0)-1)-nY.
```

Its positivity, physical x0(B0)>0, and nY>=0 imply **e+f>1**. Set

```
H=cv+dp=cn+d+l(cf+p),
E=c(e+f)+p-R > 0.
```

The exact face46 deficit has the decomposition

```
(K+gH)(q46-R)
 = (h-gR-i-T)H
   + i(cn+d+lE)
   + T(cn+d)
   + (lT-1)(cf+p)
   + E  > 0.
```

Every term is nonnegative and several are strictly positive: h-gR>=i+T
comes from the source row3 equation; lT>1 comes from UA>0; E>0 follows from
c>1, e+f>1, p>=0 and R<1. Therefore **q46>R**, with no R<=ce restriction.

At44 and60 the deficit is one, also greater than R. Their normalized mean
therefore satisfies q>R. Using g0(C)<=0 and y>0 gives

```
bGC > (b+ac)q > (b+ac)R.
```

Since `(b+ac)P-bD0=ac>0` and dPT<D0R, this implies **GC>dT**.
The unchanged physical27 comparison and `TGB-UA Y=T+Y>0` now give
`UA ID < GB GC`.

The four saturated rows

```
GA alpha <= VC gamma,   GB beta <= UA alpha,
GC gamma <= ID omega,   GD omega <= EB beta
```

contradict the two strict products. This proves the stated local exclusion.

## Verification boundary and reproducibility

[AveragedTerminal60.lean](../../../../../Maths/SixSpeciesClassification/AveragedTerminal60.lean)
proves the extra-face differences, occupied-mixture first-product composition,
positive remainder, and complete conditional second-product argument. Zero
weights require no physical hypotheses for their unused alternatives. The
Lean second-product input supplies explicit resident identities, the
{1,q46} deficit-label condition, and the source bounds already derived above.
It does not assume GC>dT or q46>R. Literal matrix construction and canonical
support binding have not been implemented in that Lean module.

[verify_extra_faces.py](verify_extra_faces.py) independently reconstructs all
ten relevant faces by Cramer's rule from the literal matrix. It checks **117
exact identities**, including the new remainder and actual face equations,
and rejects three intentionally corrupted identities. It also enumerates
the support selections counted above. This exact external audit supports
the written matrix application; it is not a Lean-proved certificate consumer.
See [its receipt](extra-faces-verification.json) and the checkpoint's
development/integrated Lean verification records.

The same audit confirms the identity
`(K+hk)x4(57)=K g4(41)`. Its exact rational control has a physical41 face but
negative x4(57), demonstrating that an unguarded replacement of41 by57 is
invalid. This is a counterexample to that replacement step, not to permanence.

The initial four numerical searches found no feasible counterexample to the
old second comparison. They were inconclusive and played no role in the
proof. The positive-remainder identity supplies the missing argument.

To reproduce the exact audit from the repository root, use the bundled
Python runtime (or Python with SymPy installed):

```
python -B research/six-species-classification/continuation/coverage-2026-11-28/averaged-research/verify_extra_faces.py
```

## Next research obligations

1. Regenerate and inspect every root of the four m>0 profiles. Determine which
   obligations fall in the newly proved terminal44/46/60 family; bind literal
   and canonical supports before extending any public gate.
2. Treat terminal45 mixed with60 separately. Its nonzero x0 prevents using
   the zero-source terminal row0 identity from the second-product proof.
3. Resolve community41 without assuming physical57. Handle the densest
   profile's additional30/42/43 components as needed.
4. Independently review the complete local proof, verify any new guard,
   replay all fresh obligations, and only then consider a class verdict.

The [audited next-stage targets](NEXT.md) identify two existing p=0 candidate
profiles, their exact mask binding and the still-required full-root replay.
Neither candidate is closed by this checkpoint.
