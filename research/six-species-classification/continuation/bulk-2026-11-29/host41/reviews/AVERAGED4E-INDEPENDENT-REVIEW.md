# Independent review of the three-input averaged4e theorem

**Result: PASS for the written local saturation-exclusion theorem.** This
review supplies no class verdict or boundary-coverage assertion. It reviews
`../../averaged4e/PROOF.md`; the exact reviewed hash is in
`averaged4e-independent-symbolic.json`.

The independent script `verify_averaged4e.py` imports neither the author
verifier nor the public proof implementations. It constructs the displayed
matrix directly, checks the resident equations and missing rates on fixed
faces43/58, reconstructs the terminal resident equations, and checks the
retained row5 comparison and source53 endpoint. All30 identities pass. A
deliberately omitted optional-v endpoint term is rejected. An initial
unfactored expansion was interrupted for cost; the final script checks the
stronger formal I-decomposition with independent q,p,V,X,w, then specializes
to their actual values. No assertion about varying l while holding q,p fixed
is made.

## Checks of the sign argument

1. **Ordinary source pools.** Every selected source has residents0,2,5 and
   species4 absent. Its actual block mean therefore satisfies the stated
   affine equations. The inequality H+g*s>0 holds separately at37/39 by
   physical resident2 and g<1, and at45 by its resident3 equation. Thus
   source-mean row3 saturation gives gamma<1, without an unproved sign on an
   individual source. Row4 saturation forces UA>0 because fixed43 has B0>0.
   This gives A5shift>0,s>0,GA>0,df>e and alpha*GA>UA exactly as written.

2. **Terminal physicality and retained population.** Every terminal28/29/60
   has residents2,3,4, so the mean retains their positive populations and
   the three resident equations. Row1 saturation gives M>0; X>-1 and
   physical43's v<1 first give w>0, after which the resident equations imply
   V,X>0. Thus w>1/c>q. The script directly verifies
   `Delta=-g5(terminal)+k*Z0` and
   `(k/D)*g0(terminal)=L0-g5(terminal)/D`.
   Consequently terminal29's resident0 is retained and no absent-species
   zero-growth equation is introduced for terminals28/29. The K correction
   is nonnegative and I correction nonpositive. Row0 saturation forces
   I>0 and hence I0>0.

3. **Pointwise affine comparison.** The decompositions involving l are
   exact algebraic identities at the actual parameter values. Even though
   p depends on l, the proof only uses positivity of both displayed
   summands at those values; it never infers a derivative or polynomial
   monotonicity while varying l. Kconst>0, Iconst<0, Lhat>1, and
   B0>Ihat>0 give the stated strict product inequality once the source
   estimates are available. All four growth-row inequalities preserve the
   original block masses; cancelling their product is legitimate.

4. **Source53 selection and the signs s>0,F>0.** Physical selected53 gives
   beta53>0 and U<0. Source37 then has positive row4 growth and source53
   zero, while fixed43 has positive growth. Therefore saturated row4
   requires selected39 and V39>0. Its s coefficient is
   `h*v+(h+alpha)*c*q>0`, proving s>0 and Ahat>0. Source39's row3 rate is
   strictly positive; source37/53 have rates at least -F. Since39 has
   strictly positive original mass, mean row3 saturation forces F>0.
   This argument remains valid if37 is omitted. It proves f>1 and df>e.

5. **Source53 ratio endpoint.** Every source row1 rate is nonnegative and
   selected53's is strictly positive, so GA>0 before the terminal argument
   is used. The terminal argument consequently establishes Ihat>0 without
   presupposing alpha*GA>UA. The barred comparison then gives ybar>-1
   using only physical43's r<1 and fr+g<1. The resulting
   `F<e*g*(1+i+T)` is strict. The mean row3 inequality gives the exact
   lower affine bound C0+C1*beta. If C1<0, beta<=beta53 is the correct
   endpoint direction. The independently checked endpoint contains the
   nonnegative new term
   `alpha*v*f*(d*(1+alpha*z)+e*(h+i))`.
   Its remaining potentially negative term -h*F is more than offset by
   the stated strict bound. C1=0 belongs to the immediate positive branch.

6. **Optional-zero boundaries and denominators.** When any u,v,t vanish,
   D=1+bk, q=(ka+t)/D, p=(ku+l)/D, alpha=j/c, Q=1+dg+eig and
   1+lJ stay strictly positive because the twelve core magnitudes are
   positive. No division by an optional magnitude occurs. Physical43
   still gives 0<=v<1. In the source53 endpoint the optional-v summand may
   vanish, but other strictly positive terms and the strict hF remainder
   remain. Hence none of the eight zero/nonzero optional chambers creates
   a gap in this argument.

No additional invasion-sign premise or physicality premise on an unselected
face was needed in this review. Applying the local77-family result to sign
classes still requires authenticated literal/canonical bindings, exact
selected-family matching, all-root coverage and replay of other obligations.
