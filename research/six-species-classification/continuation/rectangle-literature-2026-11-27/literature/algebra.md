# Exact algebraic certificates for the remaining LV boundary mixtures

Primary-source briefing, checked 2026-11-27. Baseline: 492 settled / 188 open; the most recent public archive is `research/six-species-classification/continuation/twelve-next-2026-11-27`. This briefing proposes experiments; no new case proof or classification change has been attempted.

**Recommendation:** first compress the coupled mixture fractions by linear-fractional optimization and exact dual identities; next try Bernstein/Handelman certificates only in the resulting bounded fraction/slack variables. Use sparse AM–GM/circuit decompositions when a few negative monomials remain. Pólya multiplication is a useful bounded search after a boundary audit, not a general guarantee for our open parameter domains.

## What the primary sources actually guarantee

### 1. Linear-fractional optimization: a direct match to mixture ratios

Charnes and Cooper, *Programming with Linear Fractional Functionals* (1962), pp.181–186, introduce `y=t*x` and a fixed denominator normalization to replace a linear-fractional objective by an LP. Their regularity assumption is a nonempty bounded feasible polyhedron; the paper explicitly proves that the transformed scale is positive under that assumption. The denominator sign must be fixed. [Original paper, CMU author archive](https://iiif.library.cmu.edu/file/Cooper_box00010_fld00009_bdl0001_doc0001/Cooper_box00010_fld00009_bdl0001_doc0001.pdf).

Boyd–Vandenberghe, *Convex Optimization* (2004), §4.3.2, pp.151–152, makes the domain `eᵀx+f>0` explicit. Its transformed LP allows scale zero; this can represent a limiting ray rather than a finite original point. For our compact fraction polytopes, prove the denominator stays positive before invoking attainment at a vertex. Appendix A.5.5 gives block elimination and Schur-complement formulas, but its definiteness statements concern symmetric matrices. They do not turn our nonsymmetric P-matrices into positive-semidefinite matrices. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf).

**Fit:** the actual source/terminal fractions used in the 464 proof already have affine gains/losses. Treat the *joint* feasible fraction polygon, including the omitted mean rows, rather than replacing it prematurely by independent intervals. A product of two affine ratios is not automatically a linear-fractional objective: either fix one fraction and optimize the other, or prove an additional monotonicity/separability property.

### 2. Handelman: exact LP certificates on polytopes, with strict boundary hypotheses

Handelman, *Representing polynomials by positive linear functions on compact convex polyhedra* (1988), Theorem I.3, p.39: if a compact polyhedron has nonempty interior and `f>0` at **every** point of it, then `f` is a finite nonnegative combination of products of its affine defining inequalities. The result is over a subfield of the reals, hence accommodates rational input/certificates. Reduce to the affine hull if the intended domain is lower-dimensional. Section III supplies examples positive except at a vertex that are **not** in this cone. [Original journal PDF](https://msp.org/pjm/1988/132-1/pjm-v132-n1-p04-s.pdf).

**Fit:** search `F = sum c_alpha * product ell_i^alpha_i`, with rational `c_alpha>=0`, on the actual fraction/slack polytope. A found identity is sound wherever the factors have their proved signs, even without compactness; compactness and strict positivity are needed for this general *existence* guarantee. Strictness for our contradiction must come from a surviving positive term, not merely a nonnegative decomposition.

### 3. Bernstein: cheap exact coefficient enclosures after dimension reduction

Titi–Garloff, *Fast Determination of the Tensorial and Simplicial Bernstein Forms of Multivariate Polynomials and Rational Functions* (2017), §3, formulas (2)–(5), gives exact power-to-Bernstein conversion and the enclosure by the minimum/maximum Bernstein coefficients on a box. On `[0,1]^n`,

`b_i^(d) = sum_{j<=i} a_j * product_s binom(i_s,j_s)/binom(d_s,j_s)`.

Thus rational input gives rational coefficients; all nonnegative coefficients certify nonnegativity, and all strictly positive coefficients certify a positive uniform lower bound. Rational subdivision and degree elevation can be checked independently. [Author-hosted original paper](https://www-home.htwg-konstanz.de/~garloff/reliable-computing-25-pp-024-037.pdf).

Sloth, *Nonnegative Polynomial with no Certificate of Nonnegativity in the Simplicial Bernstein Basis* (2017), Theorem1 states eventual positive coefficients for a polynomial strictly positive on a simplex. Section3 constructs a polynomial positive except at an isolated zero for which subdivision cannot provide a nonnegative-coefficient certificate. Consequently “subdivide until it proves all weak-boundary cases” is false. [Original preprint](https://arxiv.org/pdf/1710.05735).

**Fit:** certify one or two bounded mixture/slack variables while retaining the other positive parameters symbolically. If `F=sum x^gamma p_gamma(u,v)`, nonnegative Bernstein coefficients for every `p_gamma` are a sufficient certificate on the whole unbounded positive x-domain. This is a sufficient structural test; it may fail even when F is positive.

### 4. Pólya: useful multipliers, but homogenization creates new boundary obligations

Powers–Reznick, *A new bound for Pólya's Theorem with applications to polynomials positive on polyhedra* (2001), is available from the [author's paper archive](https://reznick.web.illinois.edu/11200.pdf). Their 2006 paper restates the quantitative result as Theorem1: for a degree-d homogeneous form positive on the **closed** standard simplex, sufficiently large multiplication by `(sum x)^N` gives positive coefficients; the bound depends inversely on the strictly positive simplex minimum. [Powers–Reznick, *A quantitative Pólya's Theorem with corner zeros*, 2006](https://www.math.emory.edu/~vicki/pub/polya2.pdf).

The 2006 extension permits specified simple vertex zeros: the adjacent degree-d monomial coefficients must be positive. Merely knowing that zeros occur only at vertices is insufficient (their Example1). A nonzero form with an interior zero cannot acquire nonnegative coefficients by this multiplier. Hence do not apply the strict theorem after compactification without checking the new zero and infinity faces.

**Fit:** after factoring an explicitly positive monomial and separating zero-boundary cases, try small multipliers in only the troublesome parameter block. Accept a successful exact coefficient expansion directly. A failed bounded search proves nothing. Positive on `x>0` need not mean positive on its closed projective simplex.

### 5. Sparse AM–GM / circuit certificates: an alternative to millions of monomials

Iliman–de Wolff, *Amoebas, nonnegative polynomials and sums of squares supported on circuits* (2016), Theorem3.8, characterizes a circuit polynomial by the circuit number `Theta=product (c_i/lambda_i)^lambda_i`. Its global-real statement has even outer exponents and an inner-exponent parity distinction. [Original open-access paper](https://link.springer.com/article/10.1186/s40687-016-0052-2).

For our strictly positive variables, the underlying weighted AM–GM implication is sufficient without an even-exponent restriction: if `beta=sum lambda_i alpha_i`, `lambda_i>0`, `sum lambda_i=1`, then

`sum c_i x^alpha_i >= Theta*x^beta`.

Allocate positive monomial coefficients among negative terms; verify every allocation identity exactly. With rational weights `lambda_i=m_i/N`, the condition `d<=Theta` is equivalent to the rational comparison `d^N <= product (c_i/lambda_i)^m_i`. This supplies a small checkable certificate without numerical logarithms. Nonnegativity still needs a separate positive residual/equality argument when the desired conclusion is strict.

Chandrasekaran–Shah, *Relative Entropy Relaxations for Signomial Optimization* (2014 preprint; SIAM2016), §2, organizes such decompositions as SAGE relative-entropy programs. Membership is a sufficient nonnegativity certificate, not a universal characterization. Their unconstrained completeness Theorem15 requires special rational exponent geometry and `inf f>0`; Theorem16 has compactness and explicit positive upper/lower exponential bounds. Neither applies automatically to our positive orthant with variables approaching zero/infinity. [Original preprint](https://arxiv.org/pdf/1409.7640).

Magron–Wang, *SONC Optimization and Exact Nonnegativity Certificates via Second-Order Cone Programming* (2020; revised2021), §6/Algorithm5, gives numeric-symbolic rounding/projection to exact rational sum-of-binomial-squares certificates with rational exponents. Its stated exact-recovery guarantees concern the specified PN-polynomials in the **interior of the SONC cone**. Positive polynomial values alone do not establish this cone-interior assumption. [Author-hosted paper](https://wangjie212.github.io/jiewang/research/soncopt.pdf).

## Concrete experiments to authorize after this briefing

1. **Root0 pair `1c9528c10:180408010` / `589528c10:580408010`: joint projective fraction compression.** Start with the actual five/six-community families `(21,42,46,51,60)` and `(21,23,42,46,51,60)`. Keep every growth-row constraint while eliminating total masses. Enumerate exact vertex/ray regimes of the remaining fraction polygon or use Charnes–Cooper for a genuinely affine ratio. A rational LP at fixed coefficients only discovers a candidate dual multiplier; a uniform proof must give symbolic multipliers whose signs follow throughout the guarded coefficient region. Export the multiplier identity and all denominator signs, rather than a numerical optimizer's verdict.

2. **Residual one/two-variable gap: partial Bernstein or Handelman.** Reuse the actual loss coordinates from the prior rectangle proof. Normalize a proved fraction interval to `[0,1]`; use a simplex or genuine polygon if fractions are coupled. Test low degrees first, using exact rational conversion and a finite rational subdivision tree. Keep unbounded parameters symbolic when possible. If a boundary coefficient is zero, factor/stratify it or use a separate exact boundary lemma; do not silently insert an epsilon. Apply first to the same root0 pair, then to `5ca528420:540408400` only after deriving its actual domain.

3. **Sparse circuit search before another full positive expansion.** On the reduced gap, identify each negative exponent lying in a convex hull of positive exponents. Solve for small rational AM–GM weights and coefficient allocations, then perform only exact identity and rational-power checks in the acceptance checker. This may replace a dense expansion, but SONC/SAGE infeasibility is not a refutation of positivity. The original coefficient dependencies must remain in the polynomial or in explicitly proved constraint factors.

4. **`76c490220:544400200`: cone compression, not unchecked virtual feasibility.** Its saved rational example already disproves unconditional positivity of the virtual full equilibrium. Keep row1 and row5 simultaneously and seek a Farkas-style positive combination that compensates the term `-l*t*L` in the failed row-five product estimate. Test a projective normalization of those two rows before choosing a positivity backend. An exact scalar combination discovered for one matrix does not establish all magnitudes. No new calculation is included here.

## Reuse boundary and evidence location

The deployed archive already contains interval endpoints, exact affine fraction reductions, rational cone diagnostics and positive-coefficient engines; the proposed improvement is a systematic joint LP/dual description plus alternative exact bases. A keyword inspection of the current six-species Python/Markdown sources found an earlier Bernstein suggestion in `continuation/strategy-2026-11-27/proof-strategy/CRITICAL-REVIEW.md`, but no implemented Pólya/Handelman/Bernstein/SAGE/Charnes–Cooper search under those names. This is a bounded source inspection, not a claim about all mathematical equivalences already used.

Any Schur elimination must retain the exact nonsymmetric resident matrix, its determinant sign, and the affine relation to original coefficients. Schur complements of different faces are not independent free matrices. Any cone deletion must retain an exact nonnegative reconstruction of the removed inequality; strictness requires a strictly positive contribution. These are proposed acceptance conditions, not claimed new literature theorems for LV.

A completed local certificate must include the full parameter cover, weak-boundary treatment, exact matrix/face identities and guarded support tuples. Whole-class closure still requires all fresh roots and independently replayed arithmetic obligations. No general assertion is made that every polynomial positive in an open domain admits a finite certificate valid on its boundary.
