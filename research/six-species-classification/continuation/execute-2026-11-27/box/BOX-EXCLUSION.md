# All eight common-resident box selectors are excluded

The exact coefficient computation closes the proposed local target for all
eight cases. It uses the existing `PAIR-CYCLES.md` theorem, already formalized
in `Maths/SixSpeciesClassification/PairCycle.lean`; no new analytic theorem or public
checker method is needed. In particular, `FastRules.excludes(active,root)`
already returns true for every recorded box selector.

This is **not a complete certificate for any of the eight classes**. Other
selectors in their rooted components survive the finite rules. The new
`full_screen.py` therefore runs those rules before arithmetic queries and
stops each class at its first bounded blocker.

## Exact local statement

Let `B` have one of the eight signed patterns below, with strictly negative
diagonal and the indicated nonzero signs. Suppose the full equilibrium is
positive and the four selected boundary communities are physically feasible.
Relabel them to masks `15,23,43,51`, with growth signs

```text
15: 0000+-       23: 000-0+
43: 00+0-0       51: 00-+00.
```

Here `+` is strict, `-` means nonpositive, and `0` is a resident equation.
Then no positive weights on these four communities have coordinatewise
nonpositive mean growth. The zero-loss boundary is included.

The loss-to-gain species ring is `(2,3,5,4)` in these coordinates. The supports
all contain species `0,1`, but the proof needs only that each support misses
its consecutive loss/gain pair; it does not require treating the four-species
Schur complement as an independent matrix.

## Coefficient proof

Write `M=-B`, `D=det(M)>0`, `G=adj(M)`, and let `D_S` be the principal
determinant on a resident support. Every principal minor is strictly positive
for positive edge magnitudes: the independent replay expands all 63 of them
and checks that each has nonnegative coefficients and a positive constant.
For every consecutive ring pair `(i,j)`, exact coefficient equality verifies

```text
Gii*Gjj - Gij*Gji = D*D_S.
```

Define

```text
J = product over ring edges of Gij,
U = product over ring species of Gii,
V = product over ring supports of D*D_S,
E = the positive-coefficient part of the expanded polynomial J-U.
```

For each of the eight patterns, the exact computation verifies

```text
U+E-J has nonnegative coefficients,
V-E^2 has nonnegative coefficients.
```

Thus `J <= U+sqrt(V)`. The product

```text
R = product over (i,j) of (sqrt(Gii*Gjj)+sqrt(D*D_S))
```

contains `U`, `sqrt(V)`, and strictly positive mixed terms, so `J<R`.
Under the prescribed growth signs, each crossing cofactor `Gij` is positive:
the missing-rate identity `z_i=Cij*g-Cii*ell`, with `C=M^-1`, `z_i>0`,
`g>0` and `ell>=0`, forces `Cij>0`.

The existing exact two-by-two square identity gives

```text
ell*z_i*(sqrt(Cii*Cjj)+sqrt(Cii*Cjj-Cij*Cji))^2
    <= Cij^2*g*z_j.
```

Multiply around the ring. The positive full-equilibrium coordinates cancel,
and `J<R` yields `product(ell)<product(g)`. Nonpositive mean growth with
positive masses would require the reverse weak inequality. This proves the
claimed local exclusion without assuming strict negative losses in advance.

The independent replay keeps **all twelve edge magnitudes as separate positive
variables**, rather than using the existing checker's spanning-tree
normalization. Its polynomial representation uses tuples of integer exponents,
distinct from `pair_cycle.py`'s packed monomials.

| Pattern key | Terms in E | Nonzero terms in V-E² |
|---|---:|---:|
| `1c9528c10:180408010` | 12 | 16,285 |
| `1c9530a20:40430800` | 4 | 22,646 |
| `1c9530a20:140500800` | 4 | 22,646 |
| `464198a30:20190020` | 29 | 28,141 |
| `4e4509620:440500400` | 5 | 19,434 |
| `562909610:540100400` | 5 | 19,434 |
| `589528c10:580408010` | 9 | 18,213 |
| `5ca528420:540408400` | 9 | 18,213 |

All displayed margin coefficients are positive; omitted monomials have zero
coefficient. The rational attracting controls F1 and F2 are refused by the
same existing pair-cycle test.

## Representative calculation and practical consequence

For `1c9530a20:40430800`, the direct normalized Schur calculation gives

```text
C = [-(1+gc), -fa+gd,  ge,     -fb;
      hc,     -1-hd,  -he,       i;
      jc,     -jd,    -1-je,     0;
       0,     -ka,      l,    -1-kb],    rho=-C*1.
```

The raw cleared cycle-product gap has 7,978 terms and factors as `det(C)`
times a mixed-sign polynomial with 1,279 terms. The determinant has fifteen
positive monomials. More generally the actual growth-column matrix is
`C*(X-11ᵀ)`, so its determinant is the cycle-product gap. These exact CAS
identities are recorded in `representative-algebra.json`, but the mixed-sign
factorization alone does not establish positivity. The coefficient-square
comparison above supplies the proof and is much smaller to verify.

The representative box was SAT in the chart and column relaxations; the ratio
query timed out after twelve seconds. Those outcomes do not contradict the
finite proof. They show that running arithmetic before the existing finite
rules can spend time on a selector already excluded exactly.

Run `python -O -B verify_local.py` from this directory to regenerate all eight
root fields, validate their support and growth guards, repeat all 504
principal-minor checks and 32 Jacobi identities, verify the eight coefficient
comparisons, and test both attracting controls. The resulting
`local-verification.json` records the fresh scope and polynomial hashes.

The numerical probe is explicitly exploratory: it did not produce a feasible
counterexample and is not used in the proof. Whole-class progress and genuine
remaining selectors are recorded separately under `cases/`.
