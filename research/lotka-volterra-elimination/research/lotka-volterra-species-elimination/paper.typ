#let title = "When species elimination preserves persistence in Lotka–Volterra systems"
#let displaytitle = [When species elimination preserves persistence\ in Lotka–Volterra systems]
#let short = [Species elimination at original speed]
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

*Abstract.* Solving a resident species’ zero-growth equation gives a lower-dimensional Lotka–Volterra model. We prove that a connecting face inherits its persistence weights whenever every relevant reduced equilibrium reconstructs a nonnegative abundance for that resident. A second sufficient condition compares invasion profiles by convex combinations. Together with explicit checks on loss, saddle geometry and attraction, inheritance preserves the order and stability of a boundary cycle at the given time scale. Of seven catalogue deletions, only three pass the nonnegative-lift test. All seven retain their original face weights with an attained minimum score of one in the catalogue normalization. Lean verifies the cycles, the open positive basins and the table of lift heights.

= What can be carried through a deletion?

A resident species may be present at every equilibrium in a sequence of invasions. If the question concerns the species that enter and leave, it is tempting to remove that resident from the model. One can solve its zero-growth equation for its abundance and substitute the answer into the other growth rates. This reduces the dimension by one and gives a simple way to compare equilibria. What does it tell us about the invasions between them?

The difficulty arises even if we ask only which populations persist. A standard argument assigns positive weights to a group of species and checks the weighted sum of their growth rates when one or more are absent [1–3]. After elimination the smaller system can have a boundary equilibrium at which the formula for the missing resident gives a negative density. The original test says nothing directly about such a point. Yet that point must enter the test in the reduced system.

We ask when the original weights still work. A nonnegative reconstructed density at every relevant equilibrium suffices. This is a convenient first test because the reconstruction is already part of the elimination. Its failure raises a second question. Did the weights fail, or did we lose only the argument that justified them?

The seven reductions in §5 show how the first test can fail even when the weights work. Only three pass the nonnegativity test on all five connecting faces. In the other four, direct estimates recover the original weights despite negative reconstructed densities. In one example the very point with a negative reconstructed density attains the minimum positive score.

Morrison [4] studies exact trajectory reduction by integral or differential substitution. Here the eliminated species retains its original speed in the full model. Its abundance may depart from the zero-growth relation as the other populations move. We compare the two flows by asking which species persist on each connecting face and whether the same sequence of invasions attracts nearby positive trajectories.

#pagebreak(weak: true)
== Persistence on a face

Consider $dot(y)_i=y_i g_i(y)$ on the nonnegative orthant, with $g(y)=r+A y$. A face is specified by the coordinates allowed to be nonzero. In a connecting face, one species enters at the source node and another, the _loser_, disappears at the destination. The targets $S$ consist of all face species except the loser. A weight vector $w$ is positive on $S$ and zero on the loser. It is a _face certificate_ if
$ w^top g(y)>0 quad "at every nonnegative equilibrium missing a target." $
Equilibrium requires $y_i g_i(y)=0$ for all $i$. A target is missing if its coordinate is zero. Each edge may use different weights.

The distinction between a face and the whole community is essential. On a connection, persistence keeps the targets away from extinction while the loser decays. Taken together, the connections can form a cycle attracting fully positive initial states towards the extinction boundary. Thus the same analysis can prove selective persistence on faces and failure of permanence in the ambient system.

*Setting.* We use finite systems with rational input data, real states and continuous time. The weight inheritance argument allows real weights. We call the eliminated species the _pivot_. The paths of the two flows considered here may differ.

Section 2 treats a single face. Sections 3 and 4 give the additional hypotheses and proof for a cycle. Section 5 compares the seven reductions, and §6 explains the verification.

= Inheritance on a connecting face

For a target resident $p$ with $A_(p p) != 0$, let $x$ denote the retained coordinates. Reconstruct the missing coordinate by its zero-growth equation. The height and the coefficients of the reduced rates are
$ h(x)=- (r_p+sum_(j != p) A_(p j)x_j)/A_(p p), quad
  tilde(r)_i=r_i-A_(i p)r_p/A_(p p), quad
  tilde(A)_(i j)=A_(i j)-A_(i p)A_(p j)/A_(p p). $
Write $L(x)$ for the vector obtained by inserting $h(x)$ at $p$. Direct substitution gives $g_p(L(x))=0$ and $g_i(L(x))=tilde(g)_i(x)$ on every retained species.

#result("Theorem 1 (inheritance).", [Suppose $w$ is a face certificate. If every nonnegative reduced equilibrium missing a retained target has $h(x)>=0$, the restriction of $w$ is a reduced face certificate. On an invariant box $[0,C]$ carrying the reduced flow, assume the retained target set is nonempty. From every start positive on these targets, each target eventually stays above one positive bound independent of the start.])

_Proof._ If $x$ has positive support $T$, its lift is a physical equilibrium on $T union {p}$ when $h(x)>0$ and on $T$ when $h(x)=0$. It misses the same retained target. The pivot contributes zero to the weighted growth, so the source inequality proves the reduced one, including on singular supports. #check(iv+"NonnegativeLift")[Lift identities.]

To handle oscillating populations, consider the weighted product of target abundances. Take an invariant probability supported where some target is absent. Split it by exact positive support. Each support is invariant. On each conditional measure, every resident has mean growth zero. This follows by integrating the derivative of $log(x_i+epsilon)$ and taking $epsilon$ down to zero by bounded convergence. Affinity then makes the conditional mean state an equilibrium missing a target. Summing over supports gives positive mean weighted growth.

#block(breakable: false)[Arbitrarily long boundary segments with nonpositive average would yield an invariant probability contradicting this inequality. Hence for one fixed time the integrated growth is uniformly positive on the compact boundary, and by continuity wherever the product is small. The product therefore grows by a fixed factor there at each such time step. Its logarithmic derivative is bounded on the box, limiting the loss in any single step. This gives a common eventual lower bound on the product and hence on every target. $square$ #check(iv+"SelectivePersistence")[Persistence proof.]]

*When the reconstruction is negative.* A negative value rules out a physical lift by this formula. One can still compare its vector of growth rates with those at source equilibria missing a target. The following comparison transfers a lower bound simultaneously for every weighting that achieves it on the chosen source profiles.

#result("Lemma 2 (profile comparison).", [Extend a reduced growth vector $b$ by zero at the pivot. If $b>=sum_j lambda_j a_j$ coordinatewise for source profiles $a_j$, with $lambda_j>=0$ and $sum_j lambda_j=1$, every nonnegative $w$ scoring at least $m$ on each $a_j$ scores at least $m$ on $b$.])

_Proof._ Multiply by $w$ and sum. A vector scoring strictly below $m$ on $b$ therefore excludes this comparison. $square$ #check(iv+"ProfileDomination")[Comparison and separation.]

= A finite certificate for an attracting cycle

A positive lower bound on the targets leaves two matters unresolved. The species omitted from the weighting must disappear, and nearby trajectories with all species present must approach the cycle. We specify separate tests for these conclusions. In each dimension take a cyclic list of distinct nonnegative nodes. Assign each consecutive pair a proper coordinate face containing their supports. Its coordinates have a specified order, and its rates are the corresponding restriction of the ambient rates. Require different edges to have different supports, with each containing a species the other lacks.

*Boxes and loss.* Choose a positive ambient cap $C$. Use its restriction on each face. At an upper face $x_i=C_i$ require the following strict inward bound in the ambient model and its weak version on each connecting face.
$ r_i+A_(i i)C_i + sum_(j != i) max(0,A_(i j)) C_j < 0. $
On each face require a row $l$ with $l_"loser"=1$, $l^top r<0$ and $l^top A<=0$ componentwise. The row may have mixed signs. Require the target set to be nonempty and to have a face certificate. #check(iv+"CertifiedFace")[Exact face tests.]

*Nodes and the incoming species.* In face coordinates the source has just the invader absent, and the destination has just the loser absent. These two species differ. At each node $u$, require positive abundances and zero rates on its resident set $R$. Require the source strictly below the face caps and the invader rate positive there. For each resident block $B=A_(R R)$ supply a positive diagonal $D$, a number $gamma>0$ and a factorization
$ -(D B+B^top D)=2 gamma I + H^top "diag"(s) H, quad s>=0. $
The formal test pads this identity by a zero row and column at the missing species. #check(iv+"CertifiedSink")[Resident test.] #check(iv+"CertifiedConnection")[Branch test.]

#block(breakable: false)[*Boundary geometry.* For each ambient coordinate $d$, choose an edge to inspect when $x_d=0$. On each node support and each open-edge support missing $d$, the assigned face must cover every coordinate except $d$. Within that face the support must contain either all residents at its source or all residents at its destination. This finite condition provides a neighborhood in the boundary in which the same support alternatives hold. Finally supply a single ambient vector $q>0$ with $q^top g(u)<0$ at every node. This vector serves a different purpose from the individual face weights. #check(iv+"FacetDynamics")[Facet tests.]]

*Two kinds of weight.* Each face weighting gives positive growth when a target is missing at an equilibrium of that face. The ambient vector gives negative growth at all the nodes of the cycle. These signs are compatible. A species can be a target on one face and disappear on another. The ambient product becomes small as a trajectory approaches any part of the cycle.

*Matching two cycles.* The deleted species is a self-damped resident at every node. Require the scalar Schur identities, projected nodes, corresponding face orders and losers, equal retained rates at the nodes, and restriction of $q$. Use the checks above for the source and for the reduced data, leaving just the reduced persistence inequalities to establish. For source scores the Lean input uses rows as in §6. It requires nonnegative intercept and resident slopes with at least one strict inequality. #check(iv+"CatalogueInput")[Matching.] #check(iv+"LiftCycle")[Transfer.]

= Survival of the ordered cycle

#result("Corollary 3.", [Under the matching and certificate conditions of §3, assume Theorem 1 applies on every edge. Both flows have the corresponding ordered cycle of complete heteroclinic orbits. The closure of their union is asymptotically stable in the nonnegative orthant and attracts a nonempty open set of strictly positive initial states. Direct verification of the reduced face inequalities gives the same conclusion without a lift hypothesis.])

_Proof._ Inheritance supplies the missing face inequalities. We explain how the remaining checks work in either dimension. The upper-face tests give global flows in the boxes. At a node with resident vector $u$ the function
$ V(x)=sum_(i in R) D_(i i)(x_i-u_i-u_i log(x_i/u_i)) $
has derivative at most $-gamma norm(x_R-u_R)^2$ on its resident face. In particular the resident linearization is strictly stable. The positive invasion rate gives one outgoing direction in the connecting face. The positive branch at the source is unique up to time translation. In Lean it is constructed by taking limits of first exits from a small neighborhood, with a separate uniqueness argument. #check(iv+"CertifiedUniqueness")[Branch uniqueness.]

Along this branch, the target coordinates eventually lie in a compact positive box by selective persistence. The derivative of $sum_i l_i log x_i$ is at most $l^top r<0$. The target terms are eventually bounded, so the loser decays exponentially. The limit set is now in the resident face of the destination, away from any further extinction. Every complete orbit in that compact limit set is constant at the destination. Indeed the maximum of $V$ on the set is attained, and a backward history through the maximum forces zero dissipation. This gives the forward endpoint. Extension by zeros gives the specified ambient connection. Support separation distinguishes the different open edges.

#block(breakable: false)[*Attraction on the boundary.* In a closed neighborhood of the cycle within the support neighborhood of §3, consider a complete orbit whose entire past stays there. A missing coordinate selects a face. If the invader or loser is absent, the resident estimate applied to backward limit points forces the corresponding endpoint. Otherwise the loss inequality read backwards forces a target to be absent at each backward limit point. The support alternatives then leave only the invader absent. The resident estimate gives the source as backward limit, so uniqueness places the orbit on the connecting branch. Compactness turns this description into uniform boundary attraction. Otherwise arbitrarily late first exits, translated back to time zero, would give a contrary history. #check(iv+"CertifiedHistory")[Histories.] #check(iv+"CompactCapture")[Capture.]]

*Transverse attraction.* On each edge the rate $q^top g$ is uniformly negative on both tails. The intervening interval has bounded length. Thus a single sufficiently long integration time gives negative integral everywhere on the cycle, and by continuity in a neighborhood. The product $product_i x_i^(q_i)$ contracts there over that step. A full past confined there must be on the boundary, since otherwise the product would grow without bound backwards. The same compactness argument gives attraction and stability. Strict cap inequalities place the cycle below the box top, so the neighborhood contains an open set of positive starts. $square$ #check(iv+"CharacteristicAttraction")[Stability.] #check(iv+"CertifiedBasin")[Basin.]

= Seven original-speed deletions

Use the #link(files+"research/six-species-classification/witnesses-original.json")[five original] and #link(files+"research/six-species-classification/witnesses-pruned.json")[two pruned] catalogue realizations [6]. In each the deleted resident is present at all five nodes. After deletion there are four coordinates per connecting face, three of them targets. Of the sixteen possible supports, fourteen miss at least one target. Thus we test $7 times 5 times 14=490$ face and support pairs.

#result("Theorem 4 (seven realizations).", [On each reduced edge the stored source weights restricted to the retained coordinates give a score at least one at every equilibrium missing a retained target. Each model attains one. Both the six-dimensional and the five-dimensional cycles have the conclusion of Corollary 3. Neither full system is permanent.])

#block(breakable: false)[#align(center)[#text(size: 11pt)[#table(columns: (auto,auto,auto,auto,auto,auto), align: (left,center,right,right,right,right),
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
#text(size: 10.3pt)[Table 1. Pivots use one-based labels. Counts combine all five edges of a model. Feasibility requires positive abundances exactly on the specified support. The minimum rate uses the stored normalization. Scaling the weights scales this margin.]]

#pagebreak(weak: true)
_Proof._ Of 294 feasible pairs, 85 have negative height. Theorem 1 applies on every edge of models 8306138, 10460748 and N2. In each of the other four models the origin already has negative height. The rows of §6 establish the score bound and an equality witness for every model. The remaining finite checks establish the two cycles. An open positive basin approaching the extinction boundary is incompatible with any common eventual positive lower bound on all coordinates. #check(iv+"ProfileDomination")[Both nonpermanence conclusions.] $square$

*Reading the table.* A negative minimum height records the failure of the hypothesis of Theorem 1 on at least one face. The last column records the smallest score of the restricted weights. These minima answer different questions, even when they occur at the same equilibrium.

*Two first edges.* For 2088412, the retained order is $(2,4,6,3)$. At the reduced origin $h=-1339$, and
$ (513/8,16,327415/3188,0) dot (-12390,44541,797,174) = 1. $
The point that rules out a nonnegative lift attains the positive lower bound.

On N1 the same height occurs. Insert zero at the pivot in the reduced growth profile. In source order $(1,2,4,6,3)$ the two origin profiles satisfy
$ (-1339,-1678,1693,797,174) <= (0,-1678,44541,797,174). $
Here Lemma 2 applies with the source origin alone, so the comparison works for every nonnegative weighting at this point. Other points still require checks. #check(iv+"ProfileDomination")[Origin calculations.]

= Exact certificates and verification

*Score rows.* On a reduced face write $g(x)=b+B x$. For each support $T$ the certificate supplies a rational row $d$ vanishing outside $T$. At equilibrium with exact support $T$, $d^top g(x)=0$. For an accepted support put $c=w-d$. The tests
$ c^top b>=1, quad (c^top B)_j>=0 quad (j in T) $
give $w^top g(x)>=1$. To reject a support take $c=-d$ and check a nonnegative intercept and nonnegative slopes on $T$, with at least one strict. Positivity on $T$ would imply $0=c^top g(x)>0$. Separate rational equilibria witness equality in each model. #check(iv+"WeightMargin")[Real inequalities.] #check(iv+"CatalogueWeights")[Seven applications.]

*Support and height rows.* On $T$ adjoin the pivot $p$ to form $J$. At every signed lift $y$ the original rates vanish on $J$ and the coordinates vanish outside $J$. Find a row $d$ supported on $J$ whose product with $A$ on the columns of $J$ selects one coordinate $k in J$. Then $y_k=-d^top r$. To rule out feasibility choose a retained resident with forced value at most zero. To certify feasibility supply a rational reduced equilibrium with exactly the required support and select $k=p$. This proves the recorded height for every real equilibrium on that support. Neither implication assumes uniqueness. Lean checks the rows, counts the feasible and negative entries, and checks lower bounds and attainment for the height column. #check(iv+"SupportTable")[Soundness.] #check(iv+"CatalogueSupports")[Table 1.]

#pagebreak(weak: true)
== What survives elimination?

For each of the seven realizations there is a specific set of weights on each face that works in both systems. The conclusion concerns those weights. A different weighting could put greater emphasis on a species with negative growth at a newly relevant equilibrium. Can one find a common weighting directly from the two sets of growth rates when no successful choice is known in advance? The companion paper _Which persistence weights survive species elimination?_ gives a decision procedure for this question with rational coefficients and a single nonzero pivot.

*Relation to prior work.* The boundary test draws on Jansen [1] and invariant-measure criteria [2, 3]. Bortolan and collaborators [5] analyze heteroclinic cycles for Volterra–Lyapunov stable matrices. Our resident inequalities concern specified submatrices. The result compares two coefficient systems using a common face weighting and separate checks of the connecting orbits. The seven examples concern fixed realizations. They imply no universal rule for deleting a species from a sign pattern.

*Reproduction.* The #link(files+"research/lotka-volterra-species-elimination/README.md")[verification guide] covers two rational checks against the manifests and the axiom audit. All 63 Lean modules passed kernel replay without warnings. The theorem inputs are the Lean matrices. The independent file comparison connects them to the external JSON records.

#text(size:10.3pt)[#disclosure]

#heading(numbering:none)[References]
#text(size:9.9pt)[
[1] W. Jansen. A permanence theorem for replicator and Lotka–Volterra systems. _J. Math. Biol._ 25, 411–422 (1987). #ref("10.1007/BF00277165").\
[2] S. J. Schreiber. Criteria for $C^r$ robust permanence. _J. Differential Equations_ 162, 400–426 (2000). #ref("10.1006/jdeq.1999.3719").\
[3] J. Hofbauer and S. J. Schreiber. Permanence via invasion graphs. _J. Math. Biol._ 85, 54 (2022). #ref("10.1007/s00285-022-01815-2").\
[4] R. E. Morrison. Exact reduction of the generalized Lotka–Volterra equations via integral and algebraic substitutions. _Computation_ 9, 49 (2021). #ref("10.3390/computation9050049").\
[5] M. C. Bortolan, P. Kalita, J. A. Langa and R. O. Moura. A theoretical and computational study of heteroclinic cycles in Lotka–Volterra systems. _J. Math. Biol._ 90, 28 (2025). #ref("10.1007/s00285-025-02190-4").\
[6] T. J. Picou. #link("https://github.com/tpicou/Lotka-Volterra/blob/749eb8efaf919fa9c36c0bba81169bef29039628/research/six-species-classification/paper.pdf")[Qualitative permanence with six species. A complete signed-graph census] (2026).
]
