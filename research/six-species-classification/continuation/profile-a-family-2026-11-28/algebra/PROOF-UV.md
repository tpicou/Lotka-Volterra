# The two-input local theorem: u,v >= 0, w=0

The local theorem and all 49 displayed support-family guards in
[PROOF.md](PROOF.md) remain valid after adding `M[1,5]=v>=0` to its matrix.
All twelve base magnitudes remain strictly positive, `M[0,2]=u>=0`, and
`M[5,4]=0`. The intrinsic vector is always `r=-M*1`, so its changed entries
include `r0=1-a-u+b-c` and `r1=1+d-e-v`. The assertion concerns actual
physical resident equilibria, with every selected mass strictly positive.
There are no individual growth-sign or theta-positivity guards.

The three nonempty optional patterns covered by the strict application gate
are u-only `1e9530a20:140500800`, v-only `4e5509a20:440500800`, and u/v
`2e5c58920:240018800`. Optional coefficients absent from a pattern are exactly
zero. Their displayed-to-canonical permutations are respectively
`(5,0,4,3,1,2)`, `(5,0,2,3,1,4)` and `(5,0,4,2,1,3)`. These bindings are
checked separately from the local equations. This is not a verdict for any
whole class and does not cover any w>0 pattern.

Here is a complete account of the differences from the u-only proof. Retain
its definitions P,Q,K,H,L,J,N,theta,Lu,Nu. Every one of its eight principal
determinants is unchanged: v has no resident input in the source/fixed-B
faces, row 1 is absent on fixed D and terminals 44/45, and row 1 is a
triangular dependent row on terminal 46. The exact audit reconstructs these
determinants directly, without relying on that structural description.

Aggregation, the two unused saturated inequalities and the four weighted
rows are identical. The physical fixed face B=27 now has

```
p=(ae+av+u+c)/Q>0,
B0=1-p, B4=1-jp, B3=1-h-ijp,
GB=1+kp+l(1-B3)>0.
```

Fixed D=57 and its growth GD are unaffected by v; in particular
`(1+bj+cJ)*GD=N+(a+u)(fij+gJ)>0`. Thus UA,EB>0 follow exactly as before.

Both source and B lack species 5. Their row-1 constants cancel on
subtraction, leaving the same source comparison

```
Pfi*GA-Q*EB=[fij(ae+u)+Q(1+fh)]X-Qf*g3(A)>0.
```

The source separation uses only rows 2 and 3, which are unchanged. Hence
the same actual source/terminal population differences have X,R,Z>0.
The row-5 identity is unchanged, `UA=kT-lR-Z<kT`. The cross-row-1 difference
now has the additional positive input vZ, giving

```
a*GC=P*T+b*V+(c+av)*Z-g0(C)+(ae+u)*X>P*T.
```

Consequently `GC/UA>P/(ak)`, and ID>0 follows from saturated row 1.
The two terminal eliminations use only rows 0,2,3,4,5. Those rows, their
actual nonpositive residual E=g0(C), and their positive populations X,W
give exactly the same formulas as in the u-only proof. In particular

```
K*VC=j*theta*X-[K+j(b+cli)]W-jaY+jE
```

forces theta>0 after VC>0 has already been derived. The identity
`Lu+gk*theta=KH>0` and the positive Nu remainder prove
`GD/VC>Lu/(j*theta)`, independently of any extra sign at terminal 46.

Finally put T=D0-B0, Z=D5>0 and b1=B1>0. The resident differences in
rows 0,3,4,5 are unchanged, but the lost row 1 now gives

```
ID=dT-b1-vZ, a*ID=Q*T-(c+av)*Z,
Q*GB-a*J*ID=[Q+(c+av)*J]*Z>0.
```

Thus the same fourth ratio `GB/ID>aJ/Q` holds. Multiplying all four strict
ratios and the four saturated inequalities yields the same contradiction,
because

```
Lu*J-fij*theta*k
 = kL+ijl(1+fh+ck+ghl)+u(gkJ+fijk)>0.
```

This proves the local theorem for every u,v>=0 with w=0, including both
optional-zero boundaries. Every rate divided by is proved strictly positive
first; all resident populations and unused-row residuals are actual.

`verify_uv.py` reconstructs all eight literal resident systems and checks
the complete u/v identities independently of scanner and classifier code.
The preserved u-only proof, script and receipt are not rewritten. The strict
`local_certificate.py` gate additionally checks the exact key, coefficient
zero pattern, all 36 relabelled matrix entries, a sorted valid family, scope,
positive resident Cramer bits, valid bitfield types/ranges, and absence of
contradictory signs. Whole-root exhaustion and dual arithmetic replay remain
separate requirements before any class verdict.
