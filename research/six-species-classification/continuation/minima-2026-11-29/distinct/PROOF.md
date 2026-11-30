# A nested source in two B03 minima

Use the matrix, growth notation and exact identities in the [optional-input distinct proof](../../bulk-2026-11-29/distinct/PROOF.md). Here `a=p=0`, `n>0`, and either `m>0,t=0` or `m=0,t>0`. The literal profiles are bound to canonical keys in `minimal_distinct.py`. All supports below use the displayed zero-based labels. Resident populations on selected faces are positive.

Take B=28, C=37, D=44, E=51 and at least one of A=26 and A′=27. Require the positive growth facts B0, B1, C3, D4, E2. Faces 29 and 58 may also be selected if every absent species has positive growth there. Removing their nonnegative columns preserves every weak inequality of a hypothetical nonpositive mixture. All mandatory columns retain positive weights. Renormalize their weights if needed.

Adding species 0 to A leaves its three resident equations unchanged. Its own equilibrium coordinate on A′ is A0, the row-0 growth on A. Thus either selected source gives the same positive coordinates for residents 1, 3 and 4 on A. With Q=1+ch and S=i+j(f+g), the identity Q A0=(1+b)Q+nS+t(f+g)Q gives A0>1+b. The source growth in row 2 is unchanged, and row 5 on A′ is A5+kA0. Let θ be the fraction of the total source weight on A′, allowing either endpoint. The effective source gains are (1−θ)A0 and A5+θkA0.

Suppose the retained mixture has nonpositive mean growth. Row 2 forces A2>0 since E2>0, and Q A2=(e−1)Q−(d+cm)S gives e>1. Even when A is absent, its row-5 gain is strictly positive. In fact,
```
e A5 = VD x2(D) + (e−1+d0)(1+ℓg),     d0=d+m,   VD=1+ℓ(ef+g).
```
This uses the physical D face. Row 5 now forces B5>0. Row 0 forces D0>0 through B0>0 even if θ=1. Rows 3 and 4 force E3,C4>0. Failure of any required loss sign already contradicts the mixture.

The old proof of the strict terminal gap applies at a=0. Its E3 identity forces q=i−j>0 since ac+n=n>0. The source estimates give A2<e−1 and g E2>e E3. In the high and low region coefficient checks, a0=n+t>0, and positivity of x2(C) gives (1−d0)P>e(a0k+ℓ), P=1+bk. The B5 and D0 comparisons use the actual B and D, with A5>0 proved above. Thus all strict hypotheses for the 10,753-coefficient calculation hold, and it gives
```
e(1+b) C3 D4 > g(e−1) C4 D0.
```

For the change of source, the actual B growth rates give
```
k B0−B5 = P+(kt+ℓ)(x3(B)−1)+kn(x4(B)−1).
```
Here x3(B)>0 and x4(B)−1=(h+eK+gj+mK)/(1+dK)>0 with K=i+fj. Hence k B0−B5>P−kt−ℓ>0 from P x5(C)=P−(n+t)k−ℓ>0. Writing α,β,γ,δ,ε for the weights on the pooled source, B,C,D,E, rows 0 and 5 give δD0≥α(1−θ)A0+βB0 and βB5≥α(A5+θkA0). Rows 2,3,4 give εE2≤αA2, γC3≤εE3 and δD4≤γC4. Eliminating the positive weights yields
```
E2 C3 D4 [(1−θ)A0 B5+B0(A5+θkA0)] ≤ A2 E3 C4 D0 B5.
```
The bracket equals A0 B5+B0 A5+θ A0(kB0−B5) and exceeds (1+b)B5. The strict terminal gap and growth estimates contradict the displayed inequality, including θ=1. This excludes exactly the gated selections. The class certificates separately enumerate all compatible selections at every surviving scanner root.
