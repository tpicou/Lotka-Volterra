#let title = "Which persistence weights survive species elimination?"
#let displaytitle = [Which persistence weights survive\ species elimination?]
#let short = [Persistence weights after species elimination]
#set document(title: title, author: ("Theodore J Picou",), date: datetime(year: 2026, month: 12, day: 20))
#set page(paper: "us-letter", margin: (x: 1.02in, top: 0.88in, bottom: 0.88in),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 9pt, fill: rgb("#425966"))
    #smallcaps[Theodore J Picou] #h(1fr) #short
    #v(2pt)
    #line(length: 100%, stroke: 0.45pt + rgb("#96a6ad"))
  ], footer: context align(center, text(size:10pt, counter(page).display())))
#set text(font: "Libertinus Serif", size: 11.8pt, lang: "en")
#set par(justify: true, leading: 0.66em, spacing: 0.87em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#show heading: set block(above: 0.8em, below: 0.38em)
#show math.equation.where(block: true): set block(above: 0.4em, below: 0.4em)
#show link: set text(fill: rgb("#174e68"))
#let result(label, body) = block(inset: (left: 10pt, y: 2pt), stroke: (left: 1.15pt + rgb("#426374")), [*#label* #body])
#let files = "https://github.com/tpicou/Lotka-Volterra/blob/e96d54a685e62f3bbcd4cf03a542768bf6458aaa/research/lotka-volterra-elimination/"
#let iv = files + "Maths/LotkaVolterraRelayReduction/"
#let vproof = files + "Maths/LotkaVolterraSurvivingWeights/"
#let check(file, label) = link(file + ".lean")[#text(size:10pt)[#label]]
#let ref(doi) = link("https://doi.org/" + doi)[doi:#doi]
#let byline = [#align(center)[#text(size: 21pt, weight: "semibold")[#displaytitle]\
#v(3pt)
Theodore J Picou\
#text(size: 10.5pt)[20 December 2026]]
#v(6pt)]
#let disclosure = [*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Claude Opus 5.5 provided limited input to the wider project. Codex assisted with this revision and the additional Lean checks.]
#byline

*Abstract.* A positive weighted sum of invasion rates can certify persistence of selected species. Eliminating one species may invalidate a particular sum even when a different choice works in both models. Given rational Lotka–Volterra coefficients and the targets, we decide each scalar deletion. A successful search returns rational weights. At a nonzero pivot a negative verdict rules out every real common weighting. The procedure covers singular and unbounded equilibrium sets. For a prescribed weighting and an invertible block deletion we give an equivalent finite family of linear feasibility tests. We prove the trajectory consequence under a common eventual bound and construct a bounded flow in a catalogue example. Lean checks the decisions, dynamical implications and examples.

= Introduction

There may be many ways to certify persistence of the same group of species. In a Lotka–Volterra system one such proof assigns a positive weight to each species in the group. Whenever some of them are absent at equilibrium, the weighted sum of their per-capita growth rates must be positive. If we simplify the model by eliminating one species, which of these proofs can we still use?

Consider the example in §5. Two choices of weights differ, before rescaling, by one ten-thousandth in a single coordinate. Both pass every required test in the original model. After elimination they give opposite signs at the origin. The changed weight falls on a species whose per-capita growth rate there is strongly negative. A small change in its weight can therefore consume the entire margin.

Jansen [1] and Hofbauer [2, Theorem 4] give the classical boundary test for permanence. Hofbauer, Hutson and Jansen [6, §2] discuss linear programming and lines of equilibria. Here we seek a single vector that passes two families of tests, one for each model. Separate searches could assign different weights to the same retained species. We require the weights of all retained species to agree across the two models.

There are two ways to pose the question. Given the coefficients and the target species, can we find a common weighting, or rule out every such weighting? Given a successful source weighting, which new equilibria can invalidate it? We answer the first question for one deletion with rational input data and the second for a prescribed weighting and an invertible block of eliminated species.

The first answer is constructive. The search treats whole families of equilibria, including unbounded ones, and returns rational weights whenever real ones exist at a nonzero pivot. Lean checks this decision and the separate passage from a certificate to persistence under a common eventual upper bound.

#pagebreak(weak: true)
== The common weighting problem

Write $dot(x)_i=x_i g_i(x)$ with $g(x)=r+A x$ on the nonnegative orthant. An equilibrium satisfies $x_i g_i(x)=0$ for each $i$. A _weighting_ for a target set $U$ has $w_i>0$ on $U$ and $w_i=0$ elsewhere. It certifies $U$ if
$ w^top g(x)>0 quad "at every equilibrium missing a member of" U. $
A missing species has abundance zero. Nontarget species still enter the equations. For $U=emptyset$ the test is vacuous and the weighting is zero.

At a pivot $p$ with $A_(p p) != 0$, solve $g_p=0$ and substitute into the other rates. For retained indices $i,j$ this gives
$ overline(r)_i=r_i-A_(i p) r_p/A_(p p), quad overline(A)_(i j)=A_(i j)-A_(i p) A_(p j)/A_(p p). $
A _common weighting_ certifies $U$ before deletion and, by restriction, $U without {p}$ afterwards. We keep the given time scale. No relation between projected and reduced orbits is assumed.

#result("Theorem 1 (decision).", [For every finite rational model and target set, a terminating algorithm reports a zero pivot exactly when $A_(p p)=0$. Otherwise it returns a rational common weighting if one exists over the reals, and reports infeasibility if none exists.])

Each pivot is a separate decision. A negative answer leaves open the possibility of different weights in the two systems or persistence by other means. The algorithm needs neither a list of equilibria nor an initial weighting. #check(vproof+"SchurWeightSynthesis")[Decision theorem.]

The distinction between testing and finding weights determines the order of the proof. Section 2 first removes the unknown equilibrium coordinates. This leaves a finite system of linear inequalities for the unknown weights. Section 3 reverses the question and holds the weights fixed. Section 4 states the hypotheses needed for a dynamical conclusion. Sections 5 and 6 give examples and recover the classical test when nothing is eliminated.

= Proof of the decision theorem

It would be enough to list the relevant equilibria and impose one inequality per point if there were only finitely many. A singular resident matrix can instead leave a whole line of solutions. We use one set of linear constraints for each possible set of residents, so a continuum of equilibria can be treated together.

*Boundary pieces.* For each subset $T$ missing at least one target impose $x>=0$, $x_j=0$ for $j in.not T$ and $g_i(x)=0$ for $i in T$. Every solution is a relevant equilibrium. Taking $T$ to be the positive support gives the converse. We allow additional zeros within $T$ to keep the pieces closed. Homogenize a piece as
$ t>=0, quad X>=0, quad X_j=0 thin (j in.not T), quad (t r+A X)_i=0 thin (i in T). $
Its slice at $t=1$ is the piece. Each equation can be imposed by two weak inequalities.

*Finite test lists.* We use the double-description construction [3]. Starting with the coordinate vectors in the nonnegative orthant, process one inequality $a(x)>=0$ at a time. Retain all old vectors on the allowed side and, for every pair with $a(p)>0>a(q)$, add $-a(q)p+a(p)q$. These vectors remain feasible and rational.

#pagebreak(weak: true)
*Why the list suffices.* Every real linear form $f$ nonnegative on the list is nonnegative throughout the cone. This holds initially. For the update, nonnegativity on each added vector gives
$ f(q)/a(q) <= f(p)/a(p) quad (a(q)<0<a(p)). $
Choose $lambda$ as the maximum of zero and all left ratios. It lies below every right ratio since each $p$ was retained. Then $f-lambda a$ is nonnegative on the old list, including its zero-score vectors. Apply the induction hypothesis and use $lambda a(x)>=0$ on the new cone. This proof also handles an empty side. #check(vproof+"RationalConeSearch")[Cone update.]

*Points and directions.* The extra coordinate separates two kinds of information. Positive height represents an equilibrium after division by that height. Zero height describes a direction along which a nonempty piece can extend indefinitely. The distinction determines which inequalities must be strict.

If no listed vector has positive height, apply the property to $-t$ to see that the slice is empty. Otherwise impose on each listed $(t,X)$
$ w^top (t r + A X)>0 quad (t>0),quad quad w^top A X>=0 quad (t=0). $
A positive-height vector scales to a point. A zero-height vector can be added in any nonnegative multiple to that point, so a negative score there would eventually violate the test. Conversely take the positive minimum $delta$ of score divided by height on the positive-height list. Score minus $delta t$ is nonnegative on the entire list, hence throughout the cone. This proves strict positivity on the slice even if it is unbounded. #check(vproof+"RationalBoundarySlice")[Slice lemma.]

*One rational answer.* Combine both systems' rows, inserting zero at $p$ in reduced rows. Add target signs, with $-w_i>=0$ off target, and work in the nonnegative orthant. Relax all strict rows to weak ones and form the list again. For each strict row, a real solution forces a positive score somewhere on the list by applying the property to the negated row. Every other score on that row is nonnegative. The sum of the list therefore solves all strict rows at once whenever a real solution exists. Check the sum. A preliminary search on ${0,1,2}^n$ only simplifies the output. $square$ #check(vproof+"RationalWeightSolver")[Solver.]

*Why the weak inequalities matter.* Consider the last example in §5. On its equilibrium line the target rate begins at one and decreases as the free coordinate increases. Checking only the endpoint would accept any positive target weight. The direction along the line has negative score, so the weak inequality rejects every such weight. A direction of zero score would leave the score at the endpoint unchanged. Requiring strict positivity on directions would exclude this possibility.

This distinction also matters for implementations. How much can the lists be shortened while preserving both the strict inequalities for points and the weak inequalities for directions?

#pagebreak(weak: true)
= A given weighting and a block of species

Suppose a weighting is already known, perhaps from a proof for the original community. We can then isolate the reduced equilibria that need checking. For a single deletion, a reduced equilibrium missing a retained target inherits its inequality from the source whenever the reconstructed abundance is nonnegative [5]. We extend this argument to real coefficients and an invertible block of species. We also give an exact test for the remaining equilibria.

Partition the indices into retained $K$ and eliminated $E$, with abundances $(x,z)$. Assume $A_(E E)$ invertible. Write $S=U inter K$ and $w=(u,v)$. The equations $g_E=0$ determine the unique height
$ z=h(x)=-A_(E E)^(-1)(r_E+A_(E K)x). $
The retained rates there equal the reduced rates $overline(g)(x)=g_K(x,h(x))$. Call $(x,z)$ a _signed lift_ when $x>=0$ misses a target in $S$, $g_E(x,z)=0$, and $x_i g_i(x,z)=0$ for $i in K$. The sign of $z$ is unrestricted.

#result("Theorem 2 (negative lifts).", [Suppose $w$ certifies $U$ in the source. Its restriction certifies $S$ exactly when $u^top g_K(x,z)>0$ at every signed lift with at least one negative eliminated coordinate.])

_Proof._ The signed lifts are in bijection with the relevant reduced equilibria. At any such lift with $z>=0$, the source equilibrium misses a retained target. Its certificate supplies the desired strict inequality since the eliminated rates vanish, even where some eliminated abundances are zero. Precisely the stated tests remain. $square$ #check(vproof+"SchurWeights")[Block identities and equivalence.]

#result("Theorem 3 (finite linear test).", [For fixed source weights as in Theorem 2, survival is equivalent to infeasibility of every system below. Index them by a subset $T subset.eq K$ missing a target and an index $a in E$.])

For variables $c,X,Z$ let $G=c r+A (X,Z)^top$, where the last factor denotes the stacked column of retained and eliminated abundances. Test
$ c>=1, quad X_i>=1, G_i=0 thin (i in T), quad X_i=0 thin (i in K without T), $
$ Z_a<=-1, quad G_E=0, quad u^top G_K<=0. $

_Proof._ A feasible system gives the counterexample $(X/c,Z/c)$ in Theorem 2. Conversely choose the positive retained support of a counterexample and a negative eliminated coordinate. Scale by $c>=1$ large enough to make every positive abundance on that finite support and the magnitude of the chosen negative coordinate at least one. All remaining constraints are homogeneous. The empty support is included. $square$ #check(vproof+"SchurWeightLP")[Both directions.]

Theorem 3 uses the original blocks and fixed weights. It never inverts a resident principal minor. If the weights were variables too, the last inequality would be bilinear. Theorem 1 avoids this by computing the state lists first. If the block is empty, no index $a$ is available and the test is vacuous, as it must be for a source certificate.

#pagebreak(weak: true)
= From a certificate to persistence

The search has so far concerned equilibria. To use the answer along a trajectory, we must control how long the trajectory can remain close to a state where a target is missing. A common upper bound makes it possible to take limits of time averages, including for trajectories that enter the bounded region at different times.

#result("Theorem 4 (bounded tails).", [Fix a nonempty target set $S$ in a real model with a certificate for $S$ and fix $B>=0$. There exists $d>0$ such that every global nonnegative trajectory starting positive on $S$ and eventually bounded above by $B$ in all coordinates eventually satisfies $x_i(t)>=d$ for every $i in S$. Entry times may differ. In particular this holds after a successful deletion with retained targets.])

_Proof._ *A common compact domain.* Multiply each component of the field by a smooth cutoff equal to one up to abundance $B$ in its own coordinate and zero at $B+1$. The box $[0,B+1]^n$ is invariant by tangency at its faces. The points whose forward orbits always stay at or below $B$ form a closed, forward invariant subset $K$ of the box. The two fields coincide on $K$. By uniqueness every tail in the theorem agrees, after translating time, with an orbit in $K$. If there are no such tails the claim is vacuous.

*Boundary measures.* Put $P(x)=product_(i in S) x_i^(w_i)$ and $f=w^top g$. Let $mu$ be an invariant probability on the part of $K$ where $P=0$. Exact supports are invariant because each coordinate satisfies a scalar multiplicative equation. Condition $mu$ on each support $T$ of positive mass. Each such support misses a target. On that conditional measure the mean of $g_i$ vanishes for $i in T$. Indeed, integrate the change of $log(x_i+epsilon)$ over a unit interval. Invariance gives zero for the mean of $x_i g_i/(x_i+epsilon)$. Bounded convergence as $epsilon$ decreases to zero gives the assertion without assuming integrability of $log x_i$.

Since $g$ is affine, the conditional mean state has zero resident rates, positive resident abundances and zero other abundances. It is an equilibrium to which the certificate applies. Summing the positive conditional scores with their masses gives $integral f dif mu>0$. Conditioning matters because an unconditioned mean can mix supports. #check(iv+"SelectivePersistence")[Support calculation.]

*Repulsion.* If there were arbitrarily long boundary segments with nonpositive average of $f$, a weak limit of their empirical probabilities would be invariant, supported on the boundary and have nonpositive mean. Thus for some fixed $T>0$ the integral over time $T$ is positive everywhere on the boundary. Compactness and continuity give a uniform positive gap where $P<=eta$ for some $eta>0$. An empty boundary gives a lower bound directly.

Along a positive-target orbit $(log P)'=f$. At multiples of $T$ the product grows by a fixed factor greater than one while below $eta$. From above $eta$ it can fall by at most a factor $exp(T max_K abs(f))$ in one step. The same estimate covers intermediate times. Thus $P$ eventually has a common positive lower bound. Boundedness of the other factors and positivity of the weights give the coordinate bounds. $square$ #check(vproof+"JansenPermanence")[Trajectory proof.]

#pagebreak(weak: true)
= An unsuccessful weighting and its replacement

Consider the #link(iv+"Catalogue/Sample2088412.lean")[first connecting face of model 2088412] from the seven-model study [5]. The species order is $(1,2,4,6,3)$, with the first four targeted. In these coordinates
$ A=mat(-1,0,16,0,0; 8,-1,0,16,32; -32,0,-1,0,0; 0,-1,0,-1,16; 0,-16,0,0,-1), quad
  r=vec(-1339,-1678,1693,797,174). $
Eliminate species 1. At the reduced origin, in order $(2,4,6,3)$, the rates are $(-12390,44541,797,174)$. The pivot height there is $-1339$. The stored vector is $w_0=(1,513/8,16,327415/3188,0)$. Increasing its second component by $1/10000$ preserves source eligibility. After scaling this perturbed vector by $10000$, its reduced score is $10000-12390=-2390$.

#block(breakable: false)[#align(center)[#table(columns: (auto,auto,auto), align: (left,center,right), stroke: none, inset: (x: 8pt, y: 4pt),
  table.hline(), [*Source vector*], [*Source test*], [*Reduced origin score*], table.hline(stroke: .45pt),
  [Stored $w_0$],[passes],[$1$],
  [Perturbed $10000 w_0+e_2$],[passes],[$-2390$],
  [Computed $(1,1,1,2,0)$],[passes],[$33745$], table.hline())]
#text(size:10.4pt)[Table 1. Here $e_2$ denotes the unit vector on species 2. Scores use the displayed scalings. A single nonpositive score suffices for rejection.]]

The middle row rejects a particular vector. The last row shows why a search can still succeed. Its score at the origin answers just one of the required inequalities. The proposition uses the tests on every relevant equilibrium and a separate bound on the flow.

#result("Proposition 5 (a computed certificate in a flow).", [The algorithm returns $(1,1,1,2,0)$ separately for all five pivots on this face. After deletion of species 1 the retained targets persist uniformly from all starts positive on those targets in the box with lower corner zero and upper corner
$ C=(14928841/171,5006/57,3598,175). $])

_Proof._ Exact evaluation of the five decisions and Theorem 1 certify the common weighting. For the stated deletion the restricted vector is $(1,1,2,0)$. The rational upper-face checks
$ overline(r)_i + overline(A)_(i i) C_i + sum_(j != i) max(0,overline(A)_(i j)) C_j <= 0 $
give an invariant box, hence a global flow there. Apply the compact-domain argument of Theorem 4 with the computed weights. The formal proof constructs the flow using the cap inequalities alone. $square$ #check(vproof+"SchurSynthesisExamples")[Search and persistence.] #check(vproof+"CatalogueWeightCounterexample")[Perturbation.]

*An example with no common weighting.* Take rates $(0,1+z,-u-z)$ in coordinates $(u,v,z)$, targeting $v$. The source weight $(0,1,0)$ works. Deleting $z$ gives target rate $1-u$ on the equilibrium line $v=0$, $u>=0$. Already $u=1$ rules out any positive target weight, although the origin passes. Deleting $u$ instead gives a zero pivot.

#pagebreak(weak: true)
= No deletion, scope and reproduction

#result("Corollary 6 (Jansen).", [Suppose the nonempty system has global trajectories from every nonnegative start and one eventual upper bound for all nonnegative trajectories. If a nonnegative vector has strictly positive score at every boundary equilibrium, one compact subset of the positive orthant eventually contains every positive trajectory. For rational coefficients, the original-model search decides the positive-weight condition.])

_Proof._ With no eliminated coordinates the reduced system is the original one. Each boundary equilibrium is a constant trajectory, so the boundary equilibrium set is compact. The score divided by $1+abs(sum_i g_i)$ has a positive minimum there. Adding that minimum to each weight preserves strict positivity and makes all weights positive. Theorem 4 with every species targeted gives an absorbing rectangle. The construction of Theorem 1 on just the original pieces decides the weight condition. $square$ #check(vproof+"PermanenceContract")[Common definition.] #check(vproof+"SchurSynthesisExamples")[Search to permanence.]

*Interpreting the verdict.* At the reduced origin of model 2088412, one of the three displayed vectors fails. On the equilibrium line of the second example, a single point defeats every admissible weighting. A zero pivot has a different meaning again. The proposed scalar substitution is undefined.

Theorem 4 requires an eventual upper bound. Even without common weights the targets may persist by another argument. Invasion graphs [4] use signs under additional hypotheses.

*Computational scope.* For a system with $n$ coordinates there are up to $2^n$ support subsets. Pairing every positive and negative vector at a cut may introduce many redundant vectors. Termination gives no practical guarantee for a large model. The executable searches single deletions. Theorems 2 and 3 concern prescribed weights with an arbitrary invertible eliminated block.

*Verification.* The #link(files+"research/lotka-volterra-surviving-weights/README.md")[replay instructions] cover the axiom audit. All 71 Lean modules passed kernel replay without warnings. The #link(files+"research/lotka-volterra-surviving-weights/replay.lean")[examples] exercise the decision procedure. Proposition 5 concerns one face. An attracting cycle requires additional dynamical checks [5].

#text(size:10.4pt)[#disclosure]

#heading(numbering:none)[References]
#text(size:10.1pt)[
[1] W. Jansen. A permanence theorem for replicator and Lotka–Volterra systems. _J. Math. Biol._ 25, 411–422 (1987). #ref("10.1007/BF00277165").\
[2] J. Hofbauer. #link("https://homepage.univie.ac.at/Josef.Hofbauer/89aam_pers.pdf")[A unified approach to persistence]. _Acta Appl. Math._ 14, 11–22 (1989).\
[3] K. Fukuda and A. Prodon. Double description method revisited. _LNCS_ 1120, 91–111 (1996). #ref("10.1007/3-540-61576-8_77").\
[4] J. Hofbauer and S. J. Schreiber. Permanence via invasion graphs. _J. Math. Biol._ 85, 54 (2022). #ref("10.1007/s00285-022-01815-2").\
[5] T. J. Picou. #link(files+"research/lotka-volterra-species-elimination/README.md")[When species elimination preserves persistence in Lotka–Volterra systems]. Companion paper and data (2026).\
[6] J. Hofbauer, V. Hutson and W. Jansen. #link("https://homepage.univie.ac.at/Josef.Hofbauer/87jmb_HHJ.pdf")[Coexistence for systems governed by difference equations of Lotka–Volterra type]. _J. Math. Biol._ 25, 553–570 (1987).
]
