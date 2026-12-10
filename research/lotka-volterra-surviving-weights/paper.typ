#let title = "Which persistence weights survive species elimination?"
#set document(title: title, author: ("Theodore J Picou",), date: datetime(year: 2026, month: 12, day: 9))
#set page(paper: "us-letter", margin: (x: 1.00in, top: 0.77in, bottom: 0.77in), numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.67em, spacing: 0.78em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#show heading: set block(above: 0.8em, below: 0.38em)
#show math.equation.where(block: true): set block(above: 0.42em, below: 0.42em)
#show link: set text(fill: rgb("#234e63"))
#let result(label, body) = block(inset: (left: 10pt, y: 1.5pt), stroke: (left: 1.1pt + rgb("#426374")), [*#label* #body])
#let repo = "https://github.com/tpicou/Lotka-Volterra/tree/main/"
#let proofs = "https://github.com/tpicou/Lotka-Volterra/blob/main/Maths/LotkaVolterraSurvivingWeights/"
#align(center)[#text(size: 21pt, weight: "semibold")[Which persistence weights survive\ species elimination?]\
#v(2pt)
Theodore J Picou\
#text(size: 10.5pt)[Research draft · December 2026]]
#v(4pt)

*Abstract.* Given rational Lotka–Volterra coefficients and a target set, we decide for each scalar Schur deletion whether one persistence weighting certifies the targets before deletion and the retained targets afterwards. A successful search produces rational weights. Failure at a nonzero pivot excludes every real weighting with this property. The proof covers singular and unbounded families of boundary equilibria. With every species targeted and none deleted, the weight condition is Wolfgang Jansen’s criterion for permanence under global existence and uniform ultimate boundedness. On a face of a six-species catalogue model, the search replaces an unsuccessful source weighting by small integer weights. The decision procedure, dynamical implication and examples are verified in Lean.

= A decision theorem from the original coefficients

Let $dot(x)_i=x_i g_i (x)$, where $g(x)=r+A x$, and let $U$ be the target species. We call $w$ a _persistence weighting_ for $U$ when $w_i>0$ on $U$, $w_i=0$ elsewhere, and
$ w^top g(x)>0 quad "at every" x>=0 "with" x_i g_i (x)=0 "for all" i "and" x_k=0 "for some" k in U. $
Thus a missing target calls for positive weighted invasion. Other species can be present or absent. At a candidate $p$ with $A_(p p) != 0$, eliminate $x_p$ by solving $g_p=0$ at the given coefficients. For retained species $i,j$ the new coefficients are
$ overline(r)_i=r_i-A_(i p) r_p/A_(p p), quad overline(A)_(i j)=A_(i j)-A_(i p) A_(p j)/A_(p p). $
A _common weighting_ certifies $U$ in the source and, after dropping its $p$-coordinate, certifies $U without {p}$ in this reduced system.

#result("Theorem 1 (surviving weights).", [For every finite rational model $(r,A)$ and target set $U$, a terminating algorithm decides every candidate $p$. It reports a zero pivot exactly when $A_(p p)=0$. At every other pivot it returns a rational common weighting if and only if a real common weighting exists. Otherwise it reports infeasibility.])

No boundary equilibria or candidate weights are required as input. Algebraic elimination here takes place at original speed. A persistence conclusion for trajectories also uses the boundedness hypothesis in §3. #link(proofs + "SchurWeightSynthesis.lean")[Lean statement and search.]

#pagebreak()
= Turning boundary equilibria into finite inequalities

*Step 1. Cover the boundary.* For each subset $T$ of species missing at least one target, impose $x>=0$, $x_j=0$ for $j in.not T$, and $g_i (x)=0$ for $i in T$. Every solution is a physical equilibrium missing a target. Conversely, every such equilibrium occurs by choosing its positive support. Allowing zero coordinates within $T$ makes each piece a closed polyhedron and keeps singular resident systems in the calculation.

*Step 2. Distinguish points from unbounded directions.* Homogenize each piece by introducing $t>=0$ and $X>=0$. The defining equations become
$ X_j=0 quad (j in.not T), quad (t r+A X)_i=0 quad (i in T). $
Compute rational generators $(t_l,X_l)$ of this cone. If none has positive height $t_l$, the original slice $t=1$ is empty and contributes no constraints. Otherwise the exact test on this piece is
$ w^top (t_l r+A X_l)>0 quad (t_l>0), quad w^top A X_l >= 0 quad (t_l=0). $
Indeed, a positive-height generator scales to a physical equilibrium. A zero-height generator can be added in any nonnegative multiple to a point of height one, so a negative score on that direction would eventually violate strict invasion. Conversely every point of height one has a conic representation containing a positive-height term. The strict and weak inequalities together give positive score on the point. This is why testing isolated equilibria alone can miss an obstruction. #link(proofs + "RationalBoundarySlice.lean")[Slice lemma.]

*Step 3. Find one weight vector.* Form these inequalities for the source and reduction, inserting a zero coefficient in position $p$ in every reduced row. Append the target signs. Work in the nonnegative orthant and temporarily make all strict rows weak. For the resulting rational cone compute a finite generating list $G$. If some real solution was strictly positive on a required row, that row is positive on at least one generator. All other generators have nonnegative score there. Consequently $sum_(v in G) v$ satisfies _every_ strict row whenever a real solution exists. Checking this rational sum either constructs a witness or proves infeasibility. The executable first tries small integer vectors to simplify the answer. The cone calculation makes its conclusion independent of that preliminary search. $square$

The generator construction uses rational double description [2]. On adding a half-space, retain the generators on the allowed side and take boundary intersections of pairs on opposite sides. Lean proves feasibility and the separating-linear-form property needed in both cone calculations. Enumerating supports and redundant generators can be expensive as dimension grows. #link(proofs + "RationalConeSearch.lean")[Cone update.] #link(proofs + "RationalWeightSolver.lean")[Completeness over the reals.]

#pagebreak()
= From a common weighting to permanence

*What changes at deletion?* Write $K$ for retained species and $E$ for an eliminated block with invertible $A_(E E)$. The eliminated rates vanish on the graph
$ z=h(x)=-A_(E E)^(-1) (r_E+A_(E K)x). $
Every physical reduced equilibrium $x$ lifts uniquely to $(x,h(x))$ on this graph. There the retained rates coincide with the reduced rates. If $x$ misses a retained target and $h(x)>=0$, the lift is a physical source equilibrium, so the source certificate already supplies a positive score. The eliminated species contribute zero to that score.

It follows that a given source weighting survives exactly when its retained weights give positive score at every relevant equilibrium lift with at least one negative eliminated coordinate. This characterization holds for an arbitrary invertible block. The executable in Theorem 1 searches for the weighting and tests each _single_ deletion. It can check all reduced boundary pieces directly because the pieces with nonnegative lifts impose only inequalities already satisfied by a source certificate. The fourth paper gives the sufficient case where every relevant lift is nonnegative [3]. #link(proofs + "SchurWeights.lean")[Block characterization.]

*Dynamical implication.* Suppose a successful deletion leaves at least one target. Fix a common eventual upper bound $B>=0$ for the reduced trajectories under consideration. There is $d>0$ such that every global nonnegative trajectory starting positive on the retained targets and eventually bounded above by $B$ in all coordinates eventually satisfies $x_i (t)>=d$ on each retained target. The entry time may depend on the trajectory. The proof uses the positive boundary score on a compact invariant set containing the bounded tails. For LV rates, integration of an affine per-capita rate gives that same rate at the mean state. The resident balance equations turn the relevant boundary means into equilibria, where the certificate applies. #link(proofs + "JansenPermanence.lean")[Trajectory theorem.]

#result("Corollary 2 (Jansen, no deletion).", [Take every species as a target and delete none. Suppose nonnegative LV trajectories exist globally from every nonnegative initial state and have one uniform ultimate upper bound. If a positive vector $w$ satisfies $w^top (r+A x)>0$ at every nonnegative boundary equilibrium, one compact subset of the positive orthant eventually contains every positive trajectory. For rational coefficients the original-model search decides the weight hypothesis and returns suitable rational weights whenever it holds.])

_Proof._ The empty block leaves $r,A$ unchanged and has no negative lift. Only the original boundary inequalities remain. Apply the dynamical implication to all species to obtain the absorbing rectangle $[d,B]^n$. This is Jansen’s LV criterion [1]. The real-coefficient Lean theorem also accepts nonnegative weights. Boundary equilibria are bounded constant trajectories, hence form a compact set. A sufficiently small common positive increment to all weights preserves every strict score. The algorithm decides the algebraic weight condition. Global existence and boundedness remain hypotheses. $square$

#pagebreak()
= A catalogue weighting that can be replaced

Consider the first connecting face of catalogue model 2088412. Its species order is $(1,2,4,6,3)$, with the first four targeted. In these coordinates the input is
$ A=mat(-1,0,16,0,0; 8,-1,0,16,32; -32,0,-1,0,0; 0,-1,0,-1,16; 0,-16,0,0,-1), quad
  r=vec(-1339,-1678,1693,797,174). $
Deleting species 1 gives the following per-capita rates at the reduced origin, in species order $(2,4,6,3)$.
$ overline(r)=(-12390,44541,797,174). $
The stored face weighting is $w_0=(1,513/8,16,327415/3188,0)$. Raising only the weight on species 2 by $1/10000$ preserves the source inequality. Scale the resulting vector by $10000$ and its reduced origin score is $-2390$. The table shows why the choice of weights matters.

#align(center)[#table(columns: (auto,auto,auto), align: (left,center,right), stroke: none, inset: (x: 8pt, y: 3pt),
  table.hline(), [*Source weighting*], [*Source certificate*], [*Reduced origin score*], table.hline(stroke: .45pt),
  [Stored $w_0$],[passes],[$1$],
  [Perturbed $10000 w_0+e_2$],[passes],[$-2390$],
  [Synthesized $(1,1,1,2,0)$],[passes],[$33745$], table.hline())]

Here $e_2$ denotes the unit weight on original species 2. The synthesized restriction is $(1,1,2,0)$. Lean proves that it passes at _every_ relevant reduced equilibrium. Indeed, the same source vector works separately for all five scalar deletions on this face. These certificates concern the specified face. A proof for the whole cycle also requires its other connections and attraction hypotheses. #link(proofs + "SchurSynthesisExamples.lean")[Catalogue and control proofs.]

*An infeasible deletion.* In coordinates $(u,v,z)$ take per-capita rates $(0,1+z,-u-z)$ and target $v$. The source weighting $(0,1,0)$ works because $1+z>0$ throughout the orthant. Eliminate $z$. On the boundary line $v=0$, the target’s reduced rate is $1-u$. Every point on this line with $u>=0$ is an equilibrium. At $u=1$ every admissible weight gives zero. The algorithm returns infeasible, although the origin alone would pass.

*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Claude Opus 5.5 provided limited input to the wider project.

#v(2pt)
#text(size: 10pt)[
*References and replay*\
[1] W. Jansen (1987). A permanence theorem for replicator and Lotka–Volterra systems. _Journal of Mathematical Biology_ 25, 411–422. #link("https://doi.org/10.1007/BF00277165")[doi:10.1007/BF00277165].\
[2] K. Fukuda and A. Prodon (1996). Double description method revisited. _Lecture Notes in Computer Science_ 1120, 91–111. #link("https://doi.org/10.1007/3-540-61576-8_77")[doi:10.1007/3-540-61576-8_77].\
[3] T. J. Picou (2026). _When species elimination preserves persistence in Lotka–Volterra systems_. #link(repo + "research/lotka-volterra-species-elimination/")[Paper IV, coefficients and certificates].\
#link(repo + "research/lotka-volterra-surviving-weights/")[Paper V, Lean sources, executable examples and clean replay instructions.]
]
