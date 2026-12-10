#let title = [When species elimination preserves persistence\ in Lotka–Volterra systems]
#set document(title: "When species elimination preserves persistence in Lotka–Volterra systems",
  author: ("Theodore J Picou",), date: datetime(year: 2026, month: 12, day: 9))
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.81in, bottom: 0.83in), numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 11.7pt, lang: "en")
#set par(justify: true, leading: 0.59em, spacing: 0.73em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#show heading: set block(above: 0.85em, below: 0.45em)
#show math.equation.where(block: true): set block(above: 0.45em, below: 0.45em)
#show link: set text(fill: rgb("#234e63"))
#let result(label, body) = block(inset: (left: 10pt, y: 2pt), stroke: (left: 1.2pt + rgb("#426374")), [*#label* #body])
#let repo = "https://github.com/tpicou/Lotka-Volterra/tree/main/"
#align(center)[#text(size: 21pt, weight: "semibold")[#title]\
#v(3pt)
Theodore J Picou\
#text(size: 10.5pt)[Research draft · December 2026]]
#v(5pt)

*Abstract.* A species common to the nodes of a boundary cycle can be eliminated algebraically, yet the reduced equations require their own persistence proof. We show that the original persistence weights suffice on a connecting face whenever every relevant reduced equilibrium has a nonnegative lift to the original pivot nullcline. Together with finite loss, saddle and attraction checks this gives a cycle-survival theorem at original speed. On seven six-to-five-species catalogue deletions the lift hypothesis holds in three. Nevertheless, on all seven the restricted source weights have an attained minimum weighted invasion rate of exactly one in the stored normalization. Each reduced five-edge cycle attracts a nonempty open set of strictly positive trajectories. The theorems and all seven applications are verified in Lean.

= What can be carried through a deletion?

Write $dot(y)_i = y_i g_i (y)$, where $g_i (y) = r_i + sum_j A_(i j) y_j$. Restrict attention to the species of one connecting face. Its target $S$ contains every species on the face except the species lost at the next node. A point has _exact support_ $T$ if it is positive precisely on $T$ and zero elsewhere. It is an equilibrium if $g_i (y)=0$ for every $i in T$.

A weight vector $w$ is positive on $S$ and zero at the losing species. Its face certificate requires $sum_i w_i g_i (y)>0$ at every nonnegative equilibrium missing at least one member of $S$. This is the selective-persistence version of the weighted boundary-growth criterion used in classical permanence theory [1, 2]. It addresses the species intended to remain on this face. Different faces can use different weights.

Let $p in S$ have $A_(p p) != 0$, and write $x$ for the coordinates other than $p$. Solving $g_p=0$ gives the pivot height
$ h(x) = -(r_p + sum_(j != p) A_(p j) x_j) / A_(p p). $
Substitute this height into the retained per-capita growth rates. The resulting LV equation is the scalar Schur reduction. Throughout, both equations use their given coefficients and time units ($s=1$). A deletion can change the paths taken between cycle nodes.

#pagebreak()
= Inheritance on a connecting face

Use $tilde(g)_i$ for the reduced per-capita growth rates. For retained $i,j$ their coefficients are
$ tilde(r)_i = r_i - A_(i p) r_p / A_(p p), quad
  tilde(A)_(i j) = A_(i j) - A_(i p) A_(p j) / A_(p p). $
Write $L(x)$ for the full vector obtained by inserting $h(x)$ at coordinate $p$. Direct substitution gives $g_p (L(x))=0$ and $g_i (L(x))=tilde(g)_i (x)$ for every retained $i$.

#result("Theorem 1 (inheritance of weights).", [Suppose $w$ is a source face certificate as above. If every nonnegative reduced equilibrium missing a retained target satisfies $h(x) >= 0$, then the restriction of $w$ to the retained coordinates is a reduced face certificate. On any invariant compact box carrying the reduced LV flow, let the retained target set be nonempty. If all its species start positive, every one eventually stays above a common positive bound independent of the initial state.])

_Proof._ Fix a relevant reduced equilibrium $x$ of exact support $T$. If $h(x)>0$, then $L(x)$ is an equilibrium on $T union {p}$. If $h(x)=0$, then $L(x)$ is an equilibrium on $T$. In both cases it still misses the same retained target. The weighted sum at $L(x)$ is strictly positive by the source certificate. Since the pivot summand vanishes, it equals the retained weighted sum at $x$. Applying the selective-persistence theorem for the reduced box gives the uniform eventual lower bound. The argument covers the empty support and every point of a nonisolated equilibrium family. $square$

#result("Corollary 2 (survival of a certified cycle).", [Consider a finite cycle with a self-damped resident present at every node. Assume the source has a valid cycle certificate. Suppose the Schur coefficients, face labels, projected nodes and retained node invasion rates match. On the reduced system assume the invariant-box, loss, source-branch, target-sink, transverse-attraction and face-separation conditions of the cycle certificate. If Theorem 1 applies on every edge, the original and reduced systems each have the corresponding ordered attracting boundary cycle and a nonempty open basin of positive initial conditions.])

_Proof._ The inherited inequality supplies selective persistence on each reduced face. The loss row supplies exponential decay of the outgoing loser. The endpoint certificates identify a complete heteroclinic orbit, and support separation distinguishes its image from the other edges. The ambient attraction argument uses a positive vector with strictly negative weighted growth at the nodes and the certified boundary geometry. It gives asymptotic stability of the closure of the edges and an open positive basin. The precise remaining hypotheses are the finite predicates in #link(repo + "Maths/LotkaVolterraRelayReduction/LiftCycle.lean")[the cycle theorem]. $square$

#pagebreak()
= Seven original-speed deletions

The inputs are the five original and two pruned witnesses in the six-species catalogue [3]. Each has one resident common to the five nodes. Eliminating it leaves four coordinates per connecting face, of which three are targets. Exactly 14 of the 16 possible supports miss a target. Across the seven cycles this gives $7 times 5 times 14 = 490$ face/support systems.

#result("Theorem 3 (seven-model margin).", [In each model, on each edge use the stored source weights restricted to the four retained face coordinates. At every nonnegative reduced equilibrium missing a retained target, the weighted invasion rate is at least one. For each model some edge and equilibrium attain one. With these weights the five-dimensional system has the corresponding attracting five-edge boundary cycle and a nonempty open basin of strictly positive initial conditions.])

#align(center)[#text(size: 11pt)[#table(columns: (auto,auto,auto,auto,auto,auto), align: (left,center,right,right,right,right),
  inset: (x: 6pt,y: 4.2pt), stroke: none,
  table.hline(), [*Model*],[*Pivot*],[*Feasible*],[*Negative*],[*Min. height*],[*Min. rate*], table.hline(stroke: .5pt),
  [2088412],[1],[43],[19],[$-1339$],[1],
  [6289001],[1],[46],[22],[$-793$],[1],
  [8306138],[5],[37],[0],[3918/241],[1],
  [10460748],[6],[39],[0],[10673/1025],[1],
  [10723052],[1],[46],[22],[$-64$],[1],
  [N1],[1],[46],[22],[$-1339$],[1],
  [N2],[6],[37],[0],[9977/1025],[1],table.hline()
)]]
#text(size: 10.2pt)[Table 1. Pivots use one-based species labels. Counts are over all five edges of each model. Feasibility requires positive abundances for every retained species on the specified support. A negative lift means that the reconstructed pivot abundance is negative.]

There are 294 feasible face/support pairs. Of these, 85 have a negative lift. In each of the four models with a negative lift, the reduced origin already violates the hypothesis of Theorem 1. Nonetheless, the restricted original weights pass on every feasible support. Their margin depends on the scaling of the face weights. Multiplying a face's weights by a positive constant scales its weighted growth by the same constant. The value one refers to the catalogue normalization.

For example, on the first edge of 2088412 the reduced origin has pivot height $-1339$. In the retained order $(2,4,6,3)$ its growth rates are $(-12390,44541,797,174)$. The stored weights restrict to $(513/8,16,327415/3188,0)$. Their dot product is exactly one. Here the very point that rules out a physical lift attains the positive lower bound.

_Proof of Theorem 3._ For each edge and support we verify a rational combination of resident growth rows as detailed on the next page. This yields a lower bound at every real equilibrium of the prescribed support or excludes the support. A rational equilibrium witnesses equality in each model. The finite loss, endpoint and geometry checks then give the cycle conclusion using precisely these weights. $square$

#pagebreak()
= Exact certificates and replay

For reduced coefficients $(b,B)$ let $g(x)=b+B x$. A certificate on support $T$ consists of a rational row $d$ supported on $T$ and a flag. At any equilibrium on $T$, $d^top g(x)=0$. On an accepted support put $c=w-d$. The checker verifies
$ c^top b >= 1, quad (c^top B)_j >= 0 quad (j in T). $
It follows that $w^top g(x) = c^top b + sum_(j in T)(c^top B)_j x_j >= 1$. On a rejected support take $c=-d$. The checker verifies a nonnegative intercept and nonnegative slopes on $T$, at least one strictly positive. Since all coordinates in $T$ are positive, this gives $0=c^top g(x)>0$, excluding that support. These implications concern all real equilibria, even when a resident system is singular.

The catalogue generator solves rational linear systems to find the rows. All systems it solves on these inputs are nonsingular. For attainment it supplies a nonnegative rational vector with a missing target, zero resident growth and weighted invasion equal to one. Lean verifies those facts and casts the witness to the reals. Independently, direct rational enumeration reproduces the counts, heights and minima in Table 1 from the two public witness manifests and the stored weights. The generator checks the coefficients, pivot labels and face orderings against the Lean inputs.

The executable theorem #raw("Catalogue.seven_original_weights") quantifies over all seven models. The project uses the repository's pinned Lean toolchain and mathlib revision. The paper's #link(repo + "research/lotka-volterra-species-elimination/")[replay instructions] cover the exact catalogue calculation, compilation, axiom audit and kernel replay.

*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Claude Opus 5.5 provided limited input to the wider project.

#heading(numbering: none)[References]

#block([1. W. Jansen. “A permanence theorem for replicator and Lotka–Volterra systems.” _Journal of Mathematical Biology_ *25*, 411–422 (1987). #link("https://doi.org/10.1007/BF00277165")[Publisher.]])
#block([2. S. J. Schreiber. “Criteria for $C^r$ robust permanence.” _Journal of Differential Equations_ *162*, 400–426 (2000). #link("https://schreiber.faculty.ucdavis.edu/wp-content/uploads/sites/568/2019/08/schreiber2000.pdf")[Author's copy.]])
#block([3. T. J. Picou. _Qualitative permanence with six species: a complete signed-graph census._ Research draft (2026). #link(repo + "research/six-species-classification/")[Paper and witness manifests.]])
