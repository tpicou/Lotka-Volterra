// From the classification directory: typst compile --root . supplement/supplement.typ
#set document(title: "Technical supplement to Qualitative permanence with six species",
  author: ("Theodore J Picou",))
#set page(paper: "us-letter", margin: (x: 0.93in, top: 0.85in, bottom: 0.8in), numbering: "1")
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.65em, spacing: 0.8em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 16pt)
#show math.equation.where(block: true): set block(above: 0.64em, below: 0.64em)
#let repo = "https://github.com/tpicou/Lotka-Volterra/"
#let revision = "622f36f988bd65ccd16b890fd1f13899c8f1f1a7"
#let base = repo + "blob/" + revision + "/"
#let notes = repo + "blob/622f36f988bd65ccd16b890fd1f13899c8f1f1a7/research/six-species-classification/"
#let note(name, body) = link(notes + name, body)
#let source(name, body) = link(base + "research/six-species-classification/" + name, body)
#let formal(name, body) = link(base + "Maths/SixSpeciesClassification/" + name + ".lean", body)
#show link: set text(fill: rgb("#244d66"))
#let rows = csv("../census.tsv", delimiter: "\t").slice(1).map(row => row.map(int))
#let six = rows.filter(r => r.at(0) == 6)
#let count(data, col) = data.map(r => r.at(col)).sum(default: 0)
#let pos = six.filter(r => r.at(3) == 8)
#let neg = six.filter(r => r.at(3) != 0 and r.at(3) != 8)
#let gap = six.filter(r => r.at(3) == 0)
#let group(s) = if s.len() <= 3 {s} else {group(s.slice(0, s.len()-3)) + "," + s.slice(s.len()-3)}
#let num(n) = group(str(n))
#let status(data) = num(count(data, 5))
#let stronggap = gap.filter(r => r.at(1) == 6)
#let edgeRows = csv("../census-edges.tsv", delimiter: "\t").slice(1).map(row => row.map(int))
#let nine = edgeRows.find(r => r.at(1) == 9)
#let maximal = read("../maximal-6.txt").trim().split("\n").len()
#let tbl = table.with(stroke: none, inset: (x: 7pt, y: 3pt))
#let rule = table.hline(stroke: 0.45pt)
#let small(body) = text(size: 10pt, body)
#align(center)[
  #text(size: 20pt, weight: "semibold")[Qualitative permanence with six species]\
  #text(size: 15pt)[Technical supplement: proofs and certificate methods]
  #v(0.6em)
  Theodore J Picou\

]
#v(0.6em)
The main article states the six-species classification and lists all 49 obstructions. Lean proves the classification and its edge-deletion corollary. This volume also gives analytic proofs, alternative certificates and a separate numerical census. #link(<verification-methods>)[Section 43] explains how to check each result.

*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Anthropic’s Claude Opus 5.5 contributed two local Lean results used for certificate family B01. Codex also assisted with proof integration, verification and revision of the papers.

#[
#set par(justify: false)
#show link: set text(fill: rgb("#244d66"))
#align(center, tbl(columns: (1.1fr, 2fr), align: left,
  rule, table.header([*Question*], [*Where to read*]), rule,
  [How does a witness obstruct permanence?], [The #link(<relay-witness>)[explicit relay witness] gives the matrix and boundary connections. The #link(<fast-supp>)[fast-species], #link(<broken-synchrony-supp>)[synchrony] and #link(<terminal-supp>)[terminal-component] arguments treat the other mechanisms.],
  [Which boundary measures reach the finite tests?], [#link(<boundary-appendix>)[From resident faces to return measures] proves the face induction and constructs a nonpositive occupation average. #link(<app-scc-transfer>)[Component transfer] treats upstream forcing.],
  [How are the remaining cases decided?], [#link(<ordered-input-method>)[Shared input orders] is the method used in the reader’s guide. The later appendices give the individual mixture and family exclusions.],
  [How can the claims be checked?], [#link(<verification-methods>)[Verification] describes the Lean endpoints and separately replayed arithmetic. The #link(<enumeration-supp>)[exhaustive census] gives the enumeration and consistency checks.], rule))
]

#pagebreak()
= Introduction

An interaction diagram can record that a predator benefits from its prey and that the prey is harmed, even when neither effect has been measured. How much can such a diagram tell us about coexistence? A natural starting point is a community in which the equations admit a steady state with every species present. The existence of that state leaves open what happens when the community starts at other positive abundances. Some species can become arbitrarily rare, even though the coexistence equilibrium continues to exist.

We study the Lotka–Volterra equations
$ dot(x)_i = x_i (r_i + sum_j A_(i j) x_j), quad x_i >= 0. $
Here $x_i$ is the abundance of species $i$, $r_i$ is its intrinsic per-capita growth rate, and $A_(i j)$ measures the effect of species $j$ on species $i$. We fix the six diagonal entries to be negative, so each species limits its own growth. For $i!=j$ we prescribe only the sign of $A_(i j)$, allowing zero for an absent interaction. An arc $j -> i$ carries the sign of this entry. A positive equilibrium is a vector $z>0$ satisfying $r+A z=0$.

*Qualitative permanence* requires the following for each realization $(A,r)$ of the prescribed signs admitting a positive equilibrium [1]. From every positive initial state there must be a positive solution for all forward time. A single compact subset of the positive orthant must eventually contain every solution from a positive start. The set can depend on $(A,r)$ and the entry time on the trajectory. This permits sustained oscillations. One realization with a positive equilibrium and a positive orbit approaching the boundary disproves the property.

#set par(leading: 0.58em, spacing: 0.72em)

Hofbauer, Kon and Saito [1, Theorems 2.3 and 2.7] showed that every simple directed cycle of length at least two must contain exactly one negative interaction. They proved that this condition suffices through dimension three and for several graph families in arbitrary dimension. Earlier work of Kon and Hofbauer [16] used invasion at boundary equilibria to establish permanence for a structured family. Beldiman and Halanay [2] exhibited a five-species counterexample to sufficiency of the cycle condition. It has a positive equilibrium and an attracting sequence of boundary communities. They gave witnesses for four five-species motifs [2, Proposition 6.1] and announced the converse and the four-species result [2, §6].

At six species, this left a concrete question. Does every failure that passes the cycle test contain one of those four motifs? Subdividing one interaction of the five-species example gives a six-species system with no directed triangle. Each proposed motif contains a directed triangle, so this system avoids all four. We give the matrix, construct the four connecting orbits, and prove that their cycle attracts an open set of positive initial states in @relay-witness. This counterexample first appeared in our focused account [3]. It leaves a further question. Which additional obstructions are needed, and how can one prove permanence for diagrams that avoid them?

A recent result of Bortolan, Kalita, Langa and Moura [22] proves that generalized strict diagonal dominance of an interaction matrix excludes cycles in its invasion and connection graphs for every intrinsic growth vector. Our question quantifies over every matrix with the same signs. In the spanning-path example below, all six signings guarantee permanence and each allows an unstable positive equilibrium. These realizations also lie outside the Volterra–Lyapunov stable class in the connection theorem of [22]. The supplement gives examples with a positive equilibrium and a negative Hurwitz determinant.

We call a graph *admissible* if it passes the directed-cycle test. For every admissible six-species graph, avoidance of the 49 specified signed obstructions is necessary and sufficient for qualitative permanence. One proof combines an enumeration up to relabelling with the certificates below. The Lean proof in @verification-methods uses a different finite cover. In a reducible graph, an upstream component can oscillate while influencing species downstream, so the proof of the component rule accounts for time-dependent input.

The main dynamical question is what a species can do when it is rare and a subset of the other species is present. On these boundary communities the population equations turn mean per-capita growth into an algebraic quantity. Strictly positive weighted growth can repel interior trajectories from extinction. Bortolan and coauthors [19] found cycles even for matrices whose positive dynamics converge to equilibrium. Identifying a cycle therefore leaves its effect on rare species to be proved. In the opposite direction we construct boundary cycles and a terminal boundary component that attract positive trajectories. The verification section and the accompanying source files record which arguments run in the Lean kernel, which are exact finite calculations, and which use analytic proofs. Our search through 26 November 2026 located no earlier exhaustive six-species rule in these ranges. We make no claim of absolute priority.

#pagebreak()
#set par(leading: 0.65em, spacing: 0.8em)
= An exhaustive census <enumeration-supp>

The 30 ordered off-diagonal entries independently take three signs. Burnside's lemma gives the number of isomorphism classes by averaging $3^(b(sigma))$ over the 720 permutations $sigma$, where $b(sigma)$ counts the orbits of ordered pairs of distinct species. The result is 286,181,094,816 classes among 205,891,132,094,649 labelled inputs. Each row below is disjoint from the others.

#align(center, tbl(columns: (auto, auto, auto), align: (left, right, right),
 rule, [*Verdict and reason*], [*Labelled inputs*], [*Classes*], rule,
 [Fail a necessary cycle condition], [205,839,013,557,862], [286,108,222,945],
 [Admissible, permanence proved], [#num(count(pos,4))], [#status(pos)],
 [Admissible, obstruction proved], [#num(count(neg,4))], [#status(neg)],
 [Admissible, verdict unresolved], [#num(count(gap,4))], [#status(gap)], rule))

*Enumeration.* Beginning with one vertex, append each possible pair of incoming and outgoing neighbourhoods. Retain an appended vertex if it has a maximal triple of out-degree, in-degree and reciprocal degree. Every support arises this way by first deleting a vertex with maximal triple. Sort the vertex triples and minimize the bit encoding over permutations within ties. This produces 1,540,944 unsigned supports at size six.

On a fixed support each simple cycle imposes the constraint “exactly one of these arcs is negative.” Branch on that choice and propagate the signs shared by cycles. The arcs on no cycle join distinct strongly connected components. Once the support is fixed, each such arc has two possible signs, and affects neither a within-component positive test nor the embedding of a strongly connected obstruction. For each permutation of the support fixing the cycle-arc assignment, the number of its invariant free sign choices is two to the number of its orbits on free arcs. Averaging the fixed-assignment counts over support automorphisms gives the class counts. The labelled counts use all sign choices and all labellings of the support.

*Checks.* A second program directly enumerates ternary matrices through dimension four and checks each table cell. It rebuilds labelled reducible counts through six by partitioning vertices into strongly connected components and counting signed acyclic links between blocks. An independent enumeration orders the acyclic positive arcs and counts compatible negative arcs. It recovers all 52,118,536,787 labelled admissible matrices and all 72,871,871 classes. Enumerating admissible additions to our original six-species witness separately gives 10,708 classes, including 3,053 avoiding every five-species motif. The full census independently agrees.

#pagebreak()
= Proving permanence from the strongly connected components

Fix an admissible realization and a positive equilibrium $z$. The negative of every principal submatrix is a P-matrix (all its principal minors are positive), and the flow admits a compact absorbing set [1, Lemmas 6.2 and 6.3]. Process the strongly connected components in an order from sources to sinks.

*Transfer lemma.* Suppose all previously processed species $U$ are uniformly persistent. For any ergodic invariant measure in the resulting absorbing set, let $y$ be its vector of coordinate means. A resident coordinate has mean per-capita growth zero: integrate the flow derivative of $log(x_i + epsilon)$ and take $epsilon arrow.r 0$ by dominated convergence. By affinity the mean growth is $r_i+(A y)_i$. Since $U$ has no incoming arcs from later vertices, $A_(U U)y_U = -r_U$ and hence $y_U=z_U$. Thus a component $D$ can use certificates based on boundary-equilibrium invasion rates with matrix $B=A_(D D)$, growth vector $s=r_D + A_(D U)z_U$, and equilibrium $z_D$.

In detail, if fixed positive weights $p_i$ give $sum p_i f_i(y)>0$ at every relevant boundary mean with a selected coordinate missing, the product $product x_i^(p_i)$ grows on average there. Compactness of invariant measures gives a uniform positive mean. A sufficiently long fixed time step raises the product by a factor greater than one near its zero set; bounded growth controls its fall over the same step elsewhere. This yields a compact absorbing set bounded away from zero in those coordinates. The argument also applies to one species at a time. Full support-wise proofs accompany the implementation.

Three immediate certificates use established classes [1]. Blocks of size at most three admit successive invasion. A generalized food chain admits an order with zeros below the first subdiagonal and nonnegative entries on that subdiagonal. It also admits successive invasion. If the block has no simple cycle of length at least three, a positive diagonal $D_0$ makes $D_0 B+B^top D_0$ negative definite. At any proper boundary equilibrium $y$ of the block, weights $p=D_0 z_D$ give strictly positive weighted invasion by the associated quadratic form.

Triangular blocks give a useful special case. In rank order the $i$th positive solution solves $dot(x)_i=x_i(a_i(t)-d_i x_i)$ with $d_i>0$ and continuous input from earlier ranks. Its reciprocal solves a scalar linear equation and stays positive for all forward time. Induction constructs global solutions. When a positive equilibrium exists, comparison with constant-input logistic equations proves convergence to that equilibrium at each rank. This argument allows arbitrary signs on the feed-forward couplings.

#pagebreak()
= A sign test for successive invasion

Form an auxiliary graph on the vertices of a block by placing $k -> i$ when a simple path from $k$ to $i$, $k != i$, has positive sign product. Repeatedly remove a vertex with no incoming edge among the remaining vertices. If this leaves at most two, the block is persistent. Compute paths in the original block, including paths through previously removed vertices.

*Proof.* Consider a boundary equilibrium with resident set $S$ containing all species already processed, and let $K$ be its complement within the block. Eliminating the resident equations gives the missing-species growth vector $-C z_K$, where
$ C = B_(K K) - B_(K S) B_(S S)^(-1) B_(S K). $
The diagonal entries of $C$ are negative by the principal-minor ratio. For $i != k$ its $(i,k)$ entry is a sum over simple paths from $k$ to $i$ whose internal vertices lie in $S$. Each path product has multiplier
$ det(-B_(S without T, S without T)) / det(-B_(S S)) > 0, $
where $T$ is its set of internal vertices and the empty determinant is one. Expand the bordered determinant: its terms consist of one path and a permutation on the unused resident vertices. The permutation sum gives the numerator and the path sign gives the sign of its contribution. If $i$ has no incoming positive path from any other remaining vertex, its off-diagonal entries in $C$ are nonpositive. Its missing-species growth is at least $-C_(i i) z_i > 0$. The transfer lemma then gives uniform persistence of $i$.

When only two remain, at most one feasible equilibrium is missing both and contains all previously processed block vertices. If it exists, at least one invades strictly, since the positive equilibrium is the unique saturated equilibrium of this P-matrix system [1]. Choose such a species first. At any equilibrium missing just that species the diagonal Schur formula gives positive invasion. Once it persists, the other species satisfies the same diagonal test. $square$

When three vertices remain, a stronger terminal test excludes a possible directed triangle of three negative entries after Schur elimination. Among species with positive effective intrinsic growth, draw an arrow when one blocks the other's invasion at its singleton equilibrium. Mutual blocking violates their positive two-by-two principal minor. A directed cycle would therefore require a negative triangle, so some species invades every relevant equilibrium. The pair argument finishes. Four remaining vertices can also be handled if every possible effective sign pattern passes the four-species theorem below.

#pagebreak()
= Reading permanence from paths into one species

Fix an admissible realization in any dimension, with positive equilibrium $z$. Suppose every other species can reach species $c$, and every simple path from another species to $c$ has the same sign. Then the system is permanent. Both choices of that common sign matter.

*Positive paths.* Write $M=-A$ and take $p^top=e_c^top M^(-1)$. In the cofactor for each entry of this row, the path from its source to $c$ contributes the product of its entries of $A$ times the positive principal determinant on the unused vertices. Reachability makes the row strictly positive. At a feasible proper support $S$ with equilibrium $y$, we have
$ p^top f(y)=z_c-y_c. $
If $c in.not S$, this equals $z_c>0$. Otherwise subtract the resident equations to obtain
$ z_c-y_c=-sum_(j in.not S) (M_(S S)^(-1) M_(S j))_c z_j. $
The coefficient of each $z_j$ is the sum of the signed paths from $j$ to $c$ with internal vertices in $S$, weighted by positive minor ratios. At least one such path exists. Follow any path from a missing species to $c$ and take its last vertex outside $S$. Thus $z_c-y_c>0$. The transfer lemma applies on the whole boundary.

*Negative paths.* At a support missing $c$, the growth of $c$ is a row of the Schur complement of $M_(S S)$ applied to the missing entries of $z$. Its diagonal is positive and every other entry is nonnegative by the negative signs of the paths to $c$. Hence $c$ persists. On the resulting absorbing set every invariant measure has $c$ resident. The same path expansion now gives $y_c-z_c>0$ on each remaining proper support. The weights $-e_c^top M^(-1)$ are strictly positive off $c$. Give $c$ a positive weight too. Its mean growth is zero there, so the weighted mean remains strictly positive. This proves persistence of the other species.

*A seventeen-interaction resource bound.* In zero-based labels, the recipient rows are `-000-+/0-++--/00-+--/000---/+000-+/0+++--`. Species 4 receives positive arrows from 0 and 5. Among species 1, 2 and 3 all arrows are positive, and every exit toward 4 passes through 5. A simple path leaving 5 for this set cannot subsequently reach 4 without repeating 5. The paths from 5 reaching 4 directly or through 0 are positive. Thus every simple path ending at 4 is positive. This settles the last undecided class at this density for every choice of compatible coefficients.

#pagebreak()
= Weighted sums of abundance deficits

Choose a vector $u$ and let $p^top=u^top M^(-1)$. Positivity of $p$ and of $u^top(z-y)$ at every proper feasible support gives a single average Lyapunov function for the whole boundary. For $j in.not S$ let $J=S union {j}$ and let $v_(S j)$ be column $j$ of the adjugate of $M_(J J)$, extended by zeros. With $D_S=det M_(S S)$ the resident equations give
$ D_S u^top (z-y) = sum_(j in.not S) (u^top v_(S j)) z_j. $
Indeed, the $j$th coordinate of $v_(S j)$ equals $D_S$ and its coordinates on $S$ equal $-D_S M_(S S)^(-1) M_(S j)$. It suffices that the dot products be nonnegative and at least one be positive at each proper support. The inverse weights $p$ must also be positive. A classical sufficient matrix condition for these inequalities is an $n$-step vector for $M^top$, defined by $u_J^top M_(J J)^(-1)>0$ for every nonempty $J$ [11].

The accompanying six certificates use just two or three nonzero coordinates of $u$. They compute all face columns and the columns of the full adjugate as polynomials in the interaction magnitudes. After fixing the matrix, these give strict linear inequalities in the two or three positive weights. In the two-coordinate case each nontrivial row gives an upper or a lower bound on their ratio. Exact expansion proves each applicable lower bound lies strictly below every upper bound. A three-coordinate certificate first eliminates one weight by pairing its upper and lower bounds. Hence suitable weights exist for all positive magnitudes, including values at which an individual invasion rate vanishes. The tables contain the coordinates and the verifier reconstructs every polynomial.

*Cofactors on a cyclic component.* Fix the supports carrying strictly positive mass in a proposed boundary average. Form a matrix with the corresponding invasion vectors as columns. Select $k$ species rows and $k-1$ fixed columns. If their signed cofactor vector is nonnegative, and its product with every column is nonnegative and with one column strictly positive, then some species has positive average growth. Expansion by the added column gives each product as a determinant. The replay covers 28 patterns, including 8 with eleven interactions. Some determinant signs require the inequalities forced by the cycle. The certificates express each such signed polynomial as a sum of nonnegative monomials and nonnegative monomial multiples of those inequalities. Every possible set of positive-mass supports is checked. Lean verifies the cofactor and weighted-sum implication for any number of rows.

*Realized cycles at sixteen interactions.* For each of the five sixteen-interaction classes in the return-test family we give an integer matrix and a positive integer equilibrium. Each strict-gain, strict-loss graph contains an explicit directed cycle. In the same realization a positive integer weight vector has strictly positive mean growth on every feasible proper support, proving permanence. These examples exclude a universal acyclicity proof for the five classes. The class certificates extend permanence to every realization admitting a positive equilibrium.

#pagebreak()
= A complete rule for blocks of size four

*Theorem.* A negative-diagonal six-species system whose largest strongly connected component has at most four vertices is qualitatively permanent if and only if it is admissible. For the four-species conclusion announced in [2] we give an independent finite proof.

Fix the positive-intrinsic-growth set $P$ of one block. Every feasible resident support $S$ is reachable within itself from $P ∩ S$ along positive edges. Otherwise the unreached residents receive only nonpositive external inputs and have nonpositive intrinsic growth. Their positive coordinate vector would contradict the sign-reversal characterization of a P-matrix on that principal block. This gives a finite outer list of possible supports, including when some intrinsic rates vanish. For each missing species, discard as a potential blocker any support where the Schur path test proves strictly positive growth. The same applies for positive intrinsic growth with only nonnegative inputs from residents.

Suppose a prefix $U$ of species already persists. A species $i$ is eligible when persistence of $U ∪ {i}$ has already been certified to finish the proof. If $i$ cannot invade everywhere, it has a feasible blocking support $S$ with $U ⊆ S$, $i$ absent and $f_i<=0$. Its equilibrium is saturated within $T=S ∪ {i}$. The P-matrix property gives each such principal system a unique saturated equilibrium. Thus two distinct candidates cannot both be blocked using the same $T$. List all still possible $T$ for each candidate. If there is no matching of candidates to distinct contexts, one eligible species invades everywhere and the induction advances. Every leaf is a proved terminal case. Requiring success for every feasible choice of $P$ gives a verdict independent of the coefficients.

The four-species checker enumerates all seven permitted signed assignments on each of the six unordered pairs, examines one representative of every orbit, tests all longer cycles, and exhausts growth-sign and support choices. The two-by-two exclusion is applied directly to tuples of alleged blockers. All 42,433 admissible labelled four-species patterns pass, giving 1,837 classes, of which 234 are strongly connected. This certifies the theorem after component transfer. For five and six species the implementation uses bipartite matching for the same exclusion. A successful matching leaves a potential blocker for each candidate; proving their simultaneous realizability requires further arguments.

All positive verdicts above allow the order of invasion to depend on the particular coefficients. The absorbing lower bound is uniform in positive initial states for each realization.

#pagebreak()
= Negative certificates from a fast logistic species <fast-supp>

Use any of the four five-species witnesses of [2, Proposition 6.1]. Its simple boundary cycle consists of internally stable, hyperbolic equilibria. At each source exactly one species can invade. The next equilibrium is a sink restricted to the face containing the connection. Its characteristic matrix satisfies $C q < 0$ componentwise for some $q>0$ after removing the always-resident columns.

Select a nonempty subset of interactions leaving one species, or entering one species. Write their coefficients as the matrix $b c^top$ supported on these entries. For an outgoing set, $c$ has a single entry equal to $+1$ or $-1$ and the chosen entries determine $b$. For an incoming set interchange the roles. Replace the old system by
$ dot(x)_i &= x_i [ r_i - L b_i + ((A-b c^top)x)_i + b_i u ], \
  epsilon dot(u) &= u (L+c^top x -u). $
Choose $L$ so $h(x)=L+c^top x$ is strictly positive on a compact neighbourhood of the cycle and at the positive equilibrium.

*Relay theorem.* For sufficiently small $epsilon>0$ the enlarged system has a positive equilibrium and an attracting boundary cycle. Every admissible sign pattern containing its signed interactions therefore fails qualitative permanence.

*Proof.* For the local slow manifold, choose nested boxes containing the compact cycle in their interiors, with $h>0$ on the larger box. A smooth cutoff extends the slow coefficients and the positive function $h$ to a torus, with $h$ constant and positive outside the larger box. In fast time the smooth extended system at $epsilon=0$ has a compact graph of equilibria without boundary. The sole transverse eigenvalue $-h(x)$ is uniformly negative there. Fenichel’s persistence theorem [4, Theorem 9.1] gives a nearby attracting invariant manifold for small $epsilon>0$. Its $C^1$ proximity makes it a graph by projection. Restrict to the smaller box to recover the original field. At $u=h(x)$ all old per-capita growth rates agree exactly with the seed and the relay has zero growth. All equilibria of interest lift with identical missing-species rates. The reduced field on the perturbed graph is $C^1$-close to the seed. Coordinate faces remain invariant because the old equations retain their factors $x_i$. The exact lifted equilibria lie on this graph by hyperbolic continuation within each resident face. The additional resident direction contracts.

In each union face a point on the old unstable branch enters a local attracting neighbourhood of the target sink in finite time. At the hyperbolic sink a quadratic Lyapunov function for its linearization gives a small ellipsoid with strictly inward vector field. The same inequality holds around the continued sink for sufficiently small perturbations. Choose the flight to reach the interior of this ellipsoid. The local unstable branch varies continuously in the reduced field, and continuous dependence over this fixed flight puts the perturbed branch inside the ellipsoid, where it converges to the target. A common sufficiently small $epsilon$ works for the finitely many faces. The new species is resident throughout, so its characteristic column vanishes. Simplicity gives boundary stability [2, Proposition 2.3]. With this hypothesis, $C q<0$ gives attraction in the full orthant [5, Theorem 1(b)].

For fixed such $epsilon$, invertibility of the resident and full matrices follows by Schur complementation of the relay entry. The equilibria, internal stability, missing-species signs, and strict characteristic inequality persist under small coefficient perturbations. The same face-sink argument preserves the connections. Filling extra interactions with sufficiently small coefficients gives the asserted realization. $square$

Filtering every incoming or outgoing split of the four motifs by the cycle conditions gives 41 distinct signed graphs up to permutation. They certify 59,148 admissible classes that avoid every original motif.

#pagebreak()
= Two further obstructions with five boundary saddles

*Theorem.* There are two distinct edge-minimal ten-interaction six-species obstructions, $N_1$ and $N_2$, each avoiding all four five-species motifs and all 41 relay candidates before redundancy removal. Each has a realization with a positive equilibrium and a five-saddle attracting boundary cycle. Their admissible superpatterns certify 132 additional isomorphism classes beyond the 448,402 covered by the earlier generators.

Here is $N_2$ in full. Use the matrix and column vectors
$ A = mat(-1,0,0,0,0,4; 0,-1,64,0,32,0; 0,0,-1,8,2,0;
     0,0,-64,-1,0,32; 0,-16,0,0,-1,0; -32,0,0,-32,0,-1), $
$ r = (-77,-1749,-176,-275,728,1177)^top,
 quad z=(23,43,8,13,40,25)^top. $
Direct substitution gives $r+A z=0$. Writing the resident species at each boundary equilibrium as a string, its cycle runs
$ 1346 -> 1356 -> 1256 -> 2456 -> 2346 -> 1346. $
The unique invaders, in order, are $5,2,4,3,1$. Three connecting faces admit a diagonal Lyapunov test directly. On the second and fourth faces the proper-support invasion graph is acyclic, the target is strictly saturated within the face, and the target's resident block admits a diagonal Lyapunov function. Thus [2, Lemmas 3.1 and 3.2] give the other two connecting orbits. Exact Hurwitz minors verify internal stability at each saddle. In the invader column order, $q=(16,10,13,132,1000)^top$ gives $C q < 0$. Simplicity gives boundary stability [2, Proposition 2.3], so [5, Theorem 1(b)] yields attraction from the interior. The open basin and the positive equilibrium disprove qualitative permanence for this sign class.

For $N_1$ the five supports are $1234 -> 1246 -> 1456 -> 1356 -> 1235 -> 1234$, with invaders $6,5,3,2,4$. The same face tests certify all connections, and $q=(13,100,4,1,5)^top$ works in this column order. Both matrices, their resident coordinates, growth rates, graph orders and exact face certificates are given in @app-faces. The face-sink continuation argument extends both cycles to sufficiently small additional interactions. Testing signed embeddings distinguishes the patterns.

*Minimality.* Discarding relays containing an older motif leaves 37 relays. With the four original motifs and $N_1,N_2$, this gives 43 obstructions. All 15,189 proper subsets of their interactions pass a positive test. The examples below and the additional ten-interaction four-saddle construction bring these totals to 48 and 18,256 respectively. These counts sum the subsets for each generator before identifying isomorphisms.

*Limit of the relay construction.* Enumerate all relay input and output sets and signs of $b,c$ and $A_(i j)-b_i c_j$, allowing every sign compatible with the entries even when the magnitudes are shared. Every admissible result contains an old motif or a listed relay. These obstructions cover exactly 448,402 classes. The two ten-arc obstructions raise the count to 448,534, and three nine-arc fast-resident obstructions raise it to 450,530. Later sections give the four-saddle and synchrony obstructions.

#pagebreak()
= Acyclic invasion graphs with zero rates

For a fixed realization let the vertices be all feasible proper equilibrium supports. Draw an edge $S -> T$, $S != T$, if each gained species has strictly positive growth at $S$ and each lost species has nonpositive growth at $T$. *If the graph is acyclic, an admissible system with a positive equilibrium is permanent.* On the proper equilibria of a Volterra–Lyapunov stable realization, this edge test is also the connection criterion of Bortolan, Kalita, Langa and Moura [22, Theorem 3.2]. Their weak graph [22, Definition 1.2] allows zero growth for gained species as well. Our permanence proof uses the following implication for admissible matrices, including realizations outside their stability hypothesis. The induction on faces is proved in @boundary-face-induction. The passage to a driven five-species block is proved in @scc-five-singleton.

Near a compact invariant resident set on support $I$, the resident logarithms are bounded. For an active outsider $j$ subtract $A_(j I) A_(I I)^(-1) log x_I$ from $log x_j$ to obtain $ell_j$. Its derivative equals the invasion rate at the resident equilibrium plus the Schur-complement inputs from all outsiders. A negative rate precludes departure from that set in the remote past. Outsiders with positive rates along a departing orbit are exponentially small backwards and hence integrable there.

Suppose some active outsiders $U$ have zero rate. The negative of their principal Schur block $C_(U U)$ is a P-matrix. Its sign-reversal property and linear separation give $p>0$ with $p^top C_(U U)<0$. The derivative of $p^top ell_U$ is bounded above by a constant times the sum of the positive-rate outsider coordinates. Since this bound is integrable in backward time, $p^top ell_U$ is bounded below there. Yet convergence to the resident set would force it to minus infinity. Thus every outsider participating in departure has strictly positive growth. The same estimates isolate compact resident attractors and exclude a connection returning to one through an outside species.

Induct on face size. On an infeasible face there is a nonpositive coordinate $v_j$ of the algebraic equilibrium $v=-A_(I I)^(-1) r_I$. The $j$th coordinate of $A_(I I)^(-1) log x_I$ has derivative $x_j-v_j>=x_j$. A bounded orbit cannot revisit a compact interior set infinitely often on either time tail. Its limit sets therefore lie in the boundary. On a feasible face its positive equilibrium and the P-property give a strictly invading species for every proper feasible support. The preceding boundary Morse sets give permanence by the average-growth criterion [7, Theorem 1] and a compact interior attractor [8, Theorem 3.7 and Remark 3.10]. Acyclicity orders the connecting orbits, giving the boundary decomposition for the next face. The full face has a positive equilibrium, so the induction gives permanence. This proof also works if the test includes extra edges allowing zero growth for gained species.

#pagebreak()
= Two coupled feedback loops

Consider the loops $6 -> 1 -> 5 -> 3 -> 6$ and $6 -> 2 -> 4 -> 6$, with exactly the arcs $1 -> 5$ and $2 -> 4$ negative. All other off-diagonal entries are zero. *The sign pattern is qualitatively permanent.* It illustrates the distinction between testing individual coefficients and proving a result for all magnitudes.

Give the arcs $(6 -> 1,6 -> 2,5 -> 3,2 -> 4,1 -> 5,3 -> 6,4 -> 6)$ the coefficients $(5,4,2,-3,-5,3,5)$, put $A_(i i)=-1$, and take $r=-A bold(1)$. Four species have negative growth at the origin. Species 4 has growth $-299$ at the equilibrium on $2356$, and species 5 has growth $-299$ at the equilibrium on $146$. Every candidate for the first invader therefore fails somewhere.

Nor does one fixed positive vector of invasion weights work on all the boundary equilibria. Writing $f(S)$ for the growth vector at support $S$, exact arithmetic gives
$ 299 f(emptyset) + 4 f(2356) + 6 f(146) = (-692,-603,-305,0,0,-2093). $
Every positive vector of weights has negative dot product with this sum. Yet the 18 feasible boundary supports have 44 invasion edges, no zero invasion rates and a topological order, so the invasion-graph criterion gives permanence for these coefficients [6].

For all compatible coefficients, positive row scaling preserves equilibrium feasibility and the signs of invasion rates. Positive scaling of each coordinate can set the magnitudes on a spanning tree to one. Two positive loop gains and five positive equilibrium ratios remain. At each of the 63 proper supports compute the resident coordinates and missing-species rates by bordered determinants with positive principal denominators. A finite graph has a cycle exactly when a nonempty set of marked vertices can each reach another marked vertex in one edge. Encode the feasibility of the marked supports and those edge inequalities over the seven positive reals. The independent Z3 and cvc5 calculations find this formula unsatisfiable, even allowing weak gains. Thus no realization has a cyclic invasion graph. The theorem on the preceding page yields the qualitative verdict. The independent computations include exact numerical face checks and positive controls from known cyclic systems.

#pagebreak()
= Five species and every reducible six-species system

*Theorem.* A reducible six-species sign matrix with negative diagonal is qualitatively permanent if and only if every simple directed cycle of length at least two contains exactly one negative edge and it avoids the four five-species motifs of [2]. Interactions between strongly connected components may have either sign.

For a five-species block, the four motifs exclude 603 admissible classes and the positive criteria certify the other 211,555. This gives an independent finite proof of the classification announced in [2]. Earlier positive tests left 1,986 strong five-species patterns. We discharge 47 in the eight-interaction enumeration. For 1,939 more, compare two formal face equilibria on supports $S,T$. Eliminate their common residents $H=S inter T$, and write $C$ for the Schur complement. For $i$ outside $H$ one has
$ lambda_i(T)-lambda_i(S)
 = sum_(j in T without S) C_(i j) x_j^T - sum_(j in S without T) C_(i j) x_j^S. $
The sign of each Schur entry can be constrained by its path expansion. For an arc of unknown magnitude $g>0$, the order of all numbers $g x_j^S$ agrees with that of $x_j^S$, even on formally infeasible supports. Adding these comparisons to the determinant equations excludes every potential cycle in the 1,939 cases. Two arithmetic solvers independently check each exclusion. Their input rows and the formula generators accompany the paper.

To transfer a five-species result to six, there is just one other species. An upstream singleton has logistic dynamics and is constant on the attractor of its positive absorbing interval. For a downstream singleton, let $x$ denote the five-species state, $z$ its positive equilibrium, and $A_0$ its nonsingular matrix. Write $(log y)'=c(x-z)+b(a-y)$ with $a,b>0$. Put $w=c A_0^(-1)$ and $p=exp(w log x)$, where the logarithm is coordinatewise. Then $(log p)'=c(x-z)$ and $(p/y)'=b p-b a(p/y)$. Uniform bounds above and away from zero on every $x_i$ bound $p$ in both directions. Scalar comparison bounds $y$ above and away from zero as well. Together with the smaller-block results, this proves the positive direction. A five-species obstruction persists with a decoupled logistic singleton and sufficiently small signed intercomponent coefficients by the same hyperbolic face-sink argument.

#pagebreak()
= Testing a proposed boundary itinerary

A potential cycle specifies resident supports and the signs of several species' growth rates at each support. These facts must all hold for the same interaction coefficients. The following tests use this shared information.

Fix a feasible support $H$ with coordinate vector $y$, external growth vector $lambda$, and $M=-A$. Set $y_i=0$ off $H$ and $lambda_i=0$ on $H$. Then $r=M y+lambda$. The invasion numerator at any test support $S$ is linear in $r$. Substitution expresses it as a signed sum in the known positive resident coordinates at $H$ and the missing-species rates at $H$. A resident coefficient is a bordered minor; expanding along the unmatched indices writes it as path products times positive principal minors. A missing-species coefficient comes from the intrinsic-growth column of the determinant. An alleged cycle has to satisfy the sign implications from this expansion at every visited support. A finite search checks paths in the invasion graph and discards those with contradictory inequalities. A work limit returns an undecided result. When a nonnegative integer linear combination of required inequalities gives a strict contradiction, its coefficients can be checked by exact summation.

For a fixed realization the feasible supports also obey a complementarity constraint. Every principal subsystem on a set $U$ has exactly one saturated equilibrium. Thus exactly one $S subset.eq U$ is feasible and has $lambda_i(S)<=0$ for every $i in U without S$. This holds for zero invasion rates as well. It excludes competing proposed sinks using just the simultaneous growth signs.

An additional test grows the set of abundance comparisons valid on an absorbing region. If $lambda_i(S)-p lambda_j(S)>0$ for every still possible support $S$ omitting $i$, with $p>0$, there is a common $c>0$ such that eventually $x_i>=c x_j^p$. Indeed, every ergodic measure on the face $x_i=0$ has positive mean for $f_i-p f_j$. Compactness yields a common positive integral on a fixed time interval near this face. A sufficiently small ratio $x_i/x_j^p$ places the trajectory there, and bounded rates bound its decrease over all intermediate times. Iterating this argument removes supports violating $j in S ==> i in S$. Acyclicity on the remaining supports gives permanence. The shared-driver test below also treats a case of equality where the strict mean test can fail.

#pagebreak()
= Two three-saddle cycles and a four-saddle cycle

Order the species $u_0,u_1,u_2,w_0,w_1,w_2$. Begin with diagonal $-1$, and put $A_(u_i w_i)=4a_i$, $A_(w_i u_i)=-7a_i$ for $a=(1,1,-1)$ or $a=(-1,-1,1)$. Complete the two patterns, $T_1,T_2$, with the directed cycle $w_0 -> w_1 -> w_2 -> w_0$ of coefficients $-3,3,3$. Eliminating $w_2,w_1,w_0$ gives pivots $-1,-1,-28$ and, in both cases, the slow interaction matrix
$ B=mat(-2,-9,3;3,-2,-9;-9,3,-2). $
With growth rates $(2,2,2)$ the positive equilibrium is $(1/4,1/4,1/4)$. At each unit axis the next species grows at rate 5 and the preceding one declines at rate 7. Each expanding branch converges to the next axis in its two-species face. Each row of the characteristic matrix sums to $-2$, so the resulting cycle attracts. This three-species cyclic mechanism has classical predecessors [5,9]. The six-species claim is its realization inside two edge-minimal, cycle-admissible patterns.

To reverse each elimination, write the matrix as $mat(D,b;c^top,-d)$ with $d>0$. On the critical graph $w=L+c^top x/d$ the slow matrix is $D+b c^top/d$. The fast-species argument preserves the cycle when this scalar equation is sufficiently fast. Iterating it gives attracting three-saddle boundary cycles in both six-species sign patterns.

A separate construction fixes the three row speeds at $10^6,10^9,10^11$. Put $S=sum_i u_i$ and $H=u_0 u_1 u_2/S^3$. On a forward-invariant region with $1/2<=S<=2$, the fast coordinates stay within explicit tolerances of their critical graphs, and $(log H)'<=-1/800$. The explicit region, an interior starting point, and the strict inward inequalities on all eight mass and error walls are given in @trap-three. The system has a positive equilibrium. Thus the minimum of the three slow densities tends to zero on a global positive trajectory. Lean checks this implication through the trajectory definition of qualitative permanence, independently of the singular-perturbation argument.

A third pattern $F_1$ has sign rows
#align(center, raw("-0000+ / 0-00-0 / 00-+0+ / 00--00 / 0+0+-0 / -000+-"))
Eliminating the last two residents leaves four saddles on supports $12,14,34,23$ in cyclic order. Two connections follow from diagonal Lyapunov tests. The other two use acyclic union-face tests on four and five feasible proper supports. In invading column order $4,3,2,1$, the weights $(4,5,1,6)$ give strictly negative row products. The matrix, all resident coordinates and invasion rates, principal-minor margins, graph orders and the absorption and connection arguments are given in @app-faces. Reversing both eliminations gives the asserted six-species cycle.

A second four-saddle example, $F_2$, has ten interactions. Its reduced positive equilibrium is $(86,462,2,5)$ and the four supports again run through $12,14,34,23$. All four connecting faces pass the acyclic invasion-graph test. The reduced matrix includes a mutualistic pair; its negative is a P-matrix, which gives compact absorption on every face [1, Lemma 6.3]. The exact Schur reduction, positive equilibrium, invasion signs and strict characteristic inequalities are checked in Lean. The two fast lifts yield a six-species counterexample that persists under signed edge additions.

#pagebreak()
= Comparing species that share a driver

Suppose two per-capita equations have the form $(log x_k)'=r_k-d_k x_k+a_k H(x)$, with $d_k>0$ and with $a_i,a_j$ of the same nonzero sign. Put $b_k=abs(a_k)$, $eta_k=r_k/b_k$ and $gamma_k=d_k/b_k$. Choose the order so $eta_i>eta_j$, breaking equality by $b_i>=b_j$. Subtracting the scaled logarithms cancels the shared input exactly:
$ (log(x_i)/b_i-log(x_j)/b_j)'=eta_i-eta_j-gamma_i x_i+gamma_j x_j. $
If the offset gap is positive, choose $c>0$ so small that $gamma_i c M^(b_i/b_j)$ is below half the gap on the common absorbing box of upper bound $M$. Whenever $x_i<=c x_j^(b_i/b_j)$ the derivative is bounded below by half the gap. Every positive orbit eventually satisfies the opposite weak inequality, which is forward invariant inside the box.

At equal offsets $b_i/b_j>=1$. For small enough $c$, the derivative below the wall is at least $gamma_j x_j/2$. It suffices that $integral_0^infinity x_j(t) dif t=infinity$ on each positive orbit. When all proper facets have acyclic invasion graphs this follows from their boundary Morse decompositions. A finite integral would imply $x_j(t)->0$ by bounded derivative. The omega-limit set in that facet would lie in one compact resident Morse set. Some missing species has strictly positive invasion there. Bounded resident logarithms and the vanishing outside coordinates force strictly positive limiting mean growth for this species, contradicting boundedness.

Inside the common absorbing region, the support of every boundary limit point now satisfies $j in S ==> i in S$. Every complete boundary orbit lies in a proper facet, whose Morse sets are already available. If the graph restricted to these supports is acyclic, those sets with their induced order give a Morse decomposition, and a positive invader on every set proves permanence. This yields, for example, a universal certificate for the sign pattern
#align(center, raw("-0000+ / 0-000- / 00-00+ / 000-+0 / -00--0 / 0+-0+-"))
The manifest gives its exact sign rows and the exclusion for both parameter orders. The argument can establish permanence even when realized, unrestricted invasion graphs contain directed cycles.

#pagebreak()
= A counterexample on an invariant synchrony plane

Consider the six-species pattern with recipient rows
#align(center, raw("-000-0 / 0-000- / 00-00+ / 000--0 / 000+-+ / ++-00-"))
Species 1 and 4 each receive just one external input, an inhibitory interaction from species 5. Choose their growth rates equal, their self-damping coefficients equal and their incoming coefficients equal. Their equations agree on $x_1=x_4$, so this plane is invariant. Put $p=x_1=x_4$ and order the remaining coordinates as $(p,x_2,x_3,x_5,x_6)$. The five-species interaction signs on the plane are
#align(center, raw("-00-0 / 0-00- / 00-0+ / +00-+ / ++-0-"))
These rows give motif $M_4$ of Beldiman and Halanay up to relabelling [2]. Each nonzero quotient coefficient can be chosen freely: one incoming coefficient and the diagonal of $p$ are duplicated, and each outgoing coefficient of $p$ goes to its own target. Choose the published nonpermanent realization on the plane. Both its positive equilibrium and a positive trajectory approaching the boundary lift by duplicating the coordinate $p$. This disproves qualitative permanence in six species even though the trajectory starts on a lower-dimensional subset of the strictly positive orthant. Every proper edge deletion has a positive certificate.

The construction generalizes to a partition of the species. Let $pi$ map original species onto blocks. To realize a prescribed quotient matrix $B$ on the plane $x_i=y_(pi(i))$, choose intrinsic rates constant on each block and impose
$ sum_(j : pi(j)=b) A_(i j) = B_(pi(i) b). $
Each sum involves disjoint matrix entries. Entries of both signs can give any real sum. Entries of a single sign permit all nonzero sums of that sign. An empty sum forces zero. Thus, for each target block, intersect the sign possibilities from its member rows. If they include the signs of an obstructed five-species pattern, every realization of that quotient lifts. The census checks this compatibility on the actual six-species input. Extra incoming interactions can change which quotients are realizable. Invariant synchrony subspaces and quotient networks are classical [10]. For each published motif and possible duplicated species, retain only its required inputs in both copies and choose one compatible donor for each required output. Every compatible host contains such a split. Enumerating these finite splits leaves only the displayed M4 example outside the earlier signed obstructions. The next theorem therefore turns the quotient test into an ordinary signed containment test.

#pagebreak()
= When an extra interaction breaks synchrony <broken-synchrony-supp>

*Signed extension theorem.* Every admissible six-species pattern containing the nine interactions of the preceding example fails qualitative permanence. We choose two coefficients to preserve two invasion-rate equalities when adding interactions. The exact synchrony plane can disappear.

Let $u=x_1$, $t=x_4$, and $w=log(t/u)$. Use $u$ and the other four populations as the five coordinates in M4 order. The transformed equations extend smoothly to $u=0$ for bounded $w$. At the symmetric seed, $w'=-d u(exp(w)-1)$. The M4 cycle has supports $24,245,235,135,134$ and successive expanding species $5,3,1,4,2$. At the two nodes missing the duplicate, $235$ and $135$, the driver $x_5$ represents M4 species 2 and takes respectively a positive and a zero value. At the perturbed continuations of these two nodes, tune the intrinsic rate and the driver coefficient of $t$ so $f_t=f_u$. The two-by-two linear system is nonsingular. Both lines of equilibria parametrized by $w$ persist, while the three nodes with the duplicate present continue as hyperbolic saddles.

In a neighbourhood of either line, let $e$ be the unique expanding population, $z$ the other absent populations, and $v$ the stable resident deviation. There are uniform constants $a,b,C>0$ such that
$ (log e)'>=a, quad z'_j<=-b z_j, quad D^+ norm(v)<=-b norm(v)+C(e+sum z_j). $
Up to exit at $e=rho$, these estimates bound the integrals of $e$, $z_j$ and $norm(v)$ independently of passage duration. Matching at the line makes the excess outward drift of $abs(w)$ at most $C epsilon (norm(v)+e+sum z_j)$, where $epsilon$ is the perturbation size. Thus arbitrarily long visits change the upper bound on $abs(w)$ by at most $O(epsilon)$. At a clone-present node, $w$ is part of the stable block. Ordinary finite-time continuity along each connection and these passage estimates keep near-cycle positive states in the five prescribed neighbourhoods for one circuit.

Take a return section near the outgoing branch of a clone-present node, and $V=product x_i^(q_i)$ in the five populations with the M4 attraction weights. The logarithmic derivative of $V$ is strictly negative in the saddle neighbourhoods. Flight times between them are uniformly bounded. If $V$ tends to zero along a sequence of starts on this section, a population tending to zero must reach its positive exit height during the circuit. At least one residence time then diverges. At each source the next node's expander is an absent, strictly contracting coordinate. A long visit therefore forces a long visit at the next node, all the way to the hyperbolic return section. The exits there approach its unique outgoing branch. For small enough $V$ the return lands inside the section neighbourhood and reduces $V$ by a factor of at least $exp(1)$. Iteration gives the required positive trajectory. The integrated passage estimates, backward exit limit and uniform choice of section are proved in @clone-return.

#pagebreak()
= Proving permanence when the invasion graph has a cycle

For four ten-interaction patterns the invasion graph can genuinely be cyclic. Exact rational choices realize every surviving itinerary. We prove that the boundary still repels positive trajectories by testing averages of growth rates on its recurrent components.

Let $M=-A$, let $z>0$ be the full equilibrium, and put $D_S=det M_(S S)$. For each feasible boundary support $S$ let $H_S$ equal $D_S$ times the Schur complement of $M_(S S)$ on the missing species, extended by zeros on all resident rows and columns. Then $D_S lambda(S)=H_S z$. Given a proposed collection of recurrent supports, expand the principal minors of
$ G(u)=sum_S u_S H_S $
in independent nonnegative weights $u_S$ and positive interaction magnitudes (negative diagonal normalized to unit magnitude). For the four patterns, every coefficient is nonnegative on the respective verified lists. When all interaction gains vanish, the diagonal of $G(u)$ is $sum_(S : i in.not S) u_S$ and its off-diagonal entries vanish. Thus for every nonzero choice of weights, $G(u)$ restricted to the species missing at a positive-weight node has strictly positive principal minors. All other rows and columns vanish. The P-matrix sign property applied to $z>0$ gives a strictly positive entry of $G(u) z$.

In particular, every convex combination of the invasion-rate vectors on these supports has a positive component: absorb the positive denominator $D_S$ into the corresponding weight. Separation of their compact convex hull from the nonpositive orthant yields common nonnegative weights of strictly positive mean growth. A small perturbation makes the weights strictly positive. Every invariant ergodic measure on the recurrent component has the growth vector of its resident support. The average-growth permanence theorem now applies.

For each of the four hosts, the feasibility and gain tests exclude cycles on every proper facet. Its feasible resident sets therefore give a Morse decomposition on each facet. To assemble them on the full boundary, intersect a global strongly connected component with the ordered sets of a facet. This is an order-convex subset since a path between two of its vertices lies entirely in the same component. Its Morse interval in that facet is compact. The finite unions of intervals over facets are disjoint, and the remaining complete boundary orbits connect them according to the acyclic order of components. This gives the boundary Morse decomposition required by the average-growth argument. The exact lists and polynomial coefficients are independently reproducible. A cyclic invasion graph by itself would give no verdict for any of these four patterns.

#pagebreak()
= An eleven-interaction obstruction from a terminal boundary component <terminal-supp>

The earlier sparse rule with 48 obstructions fails at eleven interactions. Consider the matrix
$ A = mat(-1,0,-19,0,0,0; 0,-1,0,0,19,-22; 16,0,-1,0,0,8; 0,13,0,-1,22,0; 4,0,0,-7,-1,0; 0,22,0,4,0,-1) $
with $r=(20,26,-31,-33,11,-28)$ and strictly positive equilibrium $z=(1,1,1,2,1,2)$. Every proper signed edge deletion has a permanence proof. We call the sign pattern $B_1$.

Restrict the strict-gain graph to arrows whose endpoints fit in a common proper face. Every boundary orbit has this property. Each of the six proper facets has an acyclic graph. In the boundary graph the six supports $1234,1345,1236,2356,1456,2456$ form a terminal strongly connected component. For $q=(7,10,9,29,27,32)$ the smallest of the six values $-q dot lambda(S)$ is $139/271>0$. Lean checks the equilibria, all proper-facet rankings, the six-node reachability and closure tests and the contraction inequalities.

*Terminal-component theorem.* For a dissipative P-matrix system as above, suppose each proper facet graph is acyclic and a terminal boundary component has $q dot lambda(S)<0$ on every one of its supports, for one $q>0$. Then an open set of positive trajectories approaches the boundary. This conclusion persists under small coefficient changes.

The facet Morse intervals for the component form an attractor $K$ in the boundary, by terminality. To see boundary stability directly, choose a closed tube about $K$ missing every other resident set. If boundary points approaching $K$ could reach its wall, their first hitting times would diverge by continuous dependence. After passing to a common facet and shifting to the hitting times, compactness gives a complete orbit whose past stays in the tube and whose present meets the wall. Its past limit is a resident set of the terminal component. Its future limit is in that component by terminality, so the entire orbit belongs to its facet Morse interval in $K$, contradicting the hit. Every nearby boundary orbit consequently stays in the tube; its limit lies in a resident set there by the acyclic facet decomposition. This proves boundary attraction. Recurrence and the resident mean calculation in @scc-mean-test now show that every ergodic measure there has the growth rates of one of its resident supports. For $h(x)=q dot (r+A x)$, all invariant measures on $K$ therefore have a common strictly negative upper bound on their means. Compactness of empirical measures gives a fixed time $T_0$ and a neighbourhood of $K$ on which the time-$T_0$ integral of $h$ is strictly negative. Choose a compact neighbourhood $N$ of $K$ whose boundary portion stays in that region under the flow and is attracted to $K$. Some multiple $T$ of $T_0$ sends that portion into the interior of $N$ while its integral of $h$ is still strictly negative. With $V(x)=product_i x_i^(q_i)$, the same estimates hold on $N inter {V<=delta}$ for small $delta>0$ by continuity and compactness. The time-$T$ map traps positive starts there and reduces $V$ by a fixed factor less than one. Bounded growth between iterates gives $V(t) arrow.r 0$. All finite-time estimates are strict and persist for nearby coefficient matrices. Small signed additions therefore preserve failure. Here the equilibrium on support $2456$ is unstable within its own face. For its resident Jacobian scaled by 2168, the second Hurwitz determinant is $-24167331584379$. The uniform contraction estimate above applies even to these resident dynamics.

#pagebreak()
= Scope of the classification
#set par(leading: 0.55em, spacing: 0.65em)
#set text(size: 11.45pt)

*Sparse theorem.* Through twelve nonzero off-diagonal interactions a six-species pattern is qualitatively permanent exactly when it passes the cycle condition and avoids the 49 signed generators. This range contains 705,854,646 classes: 32,399,106 are permanent, 117,989 are admissible failures and 673,337,551 fail the cycle condition. The last two twelve-interaction certificates are proved in @app-profile-a and @app-profile-562. At most eight interactions account for 2,583,471 classes, of which 948,217 are permanent, 118 are admissible failures and 1,635,136 violate a cycle condition. At exactly nine interactions there are #num(nine.at(3)) classes. Of these, #num(nine.at(5)) are permanent, #num(nine.at(7)) are admissible failures and #num(nine.at(3)-nine.at(5)-nine.at(7)-nine.at(9)) violate a cycle condition. Every pattern with more than 20 interactions fails the cycle condition. Indeed the edges carrying both directions form an undirected forest. A simple cycle of $k>=3$ such edges would give two oriented cycles with a total of $k$ negative signs: each reciprocal pair has exactly one negative sign. Admissibility would give a total of two. Thus at most five of the 15 unordered pairs carry a second interaction. Through ten interactions the rule decides all 55,995,694 classes. Of these, 8,487,927 are permanent, 10,411 are admissible failures, and 47,497,356 fail the cycle condition. The completed census extends the same rule to every interaction count. The adjoining census gives labelled and unlabelled counts for every density.

*An exclusion at all densities.* Among strong admissible graphs avoiding the 48 sparse obstructions, consider three nodes $R union {i}, R union {j}, R union {k}$ with the same three common residents $R$. Put $M=-A$, $D=det M_(R R)$, $P_i=det M_((R,i),(R,i))$ and $H_(i j)=det M_((R,i),(R,j))$, with the same order of $R$ in each minor. If a three-cycle occurred, the loss inequality for species $i$ at the next node would give $P_i v_i<= H_(i j) v_j$ for its positive abundance $v_i$. Multiplication forces
$ P_i P_j P_k <= H_(i j) H_(j k) H_(k i), $
with all three factors on the right positive. Expand in independent nonnegative arc magnitudes, with unit negative diagonal. For each maximal host, retain only positive-coefficient terms in each $H$ to obtain $H^+$. For every choice of $R$ and orientation the polynomial $P_i P_j P_k-H_(i j)^+ H_(j k)^+ H_(k i)^+$ has constant term one and all other coefficients nonnegative. Exact expansion verifies this over the finite list, including all edge deletions. Hence the proposed itinerary is impossible even with weak losses.

*Boundary mixtures and optional interactions.* The cone and population comparisons in @app-two-gap-cone, @app-coupled-input-extensions, @app-row-one-inputs, @app-profile-b, and @app-profile-4e exclude saturated mixtures on the indicated physical supports. The arguments in @app-profile-562, @app-averaged-extension, @app-source-terminal, @app-terminal60, and @app-post-profile-a cover further families by retaining the actual population at a shared source or terminal.

*Profile A.* Three optional interactions give eight sign classes. For every real realization admitting a strictly positive equilibrium, Lean proves qualitative permanence in the original equations. In the seven nonempty choices, every relevant saturated boundary measure must lie in one of 57 recorded roots. Their 2,039 nonempty selections reduce to 11 families. The local inequalities and their boundary cases are derived in @app-profile-a, @app-profile-a-family, @app-profile-a-w, and @app-profile-a-uvw.

*Distinct and averaged populations.* For the 21 classes in @app-bulk-optional and @app-bulk-four-input the two literal matrix families yield local mixture exclusions in Lean. The class verdicts also use finite coverage and real-arithmetic certificates. The complete replay covers 233 roots and 1,051 obligations, including 730 arithmetic obligations. The source and terminal populations keep their original weights. For all eight averaged patterns and all sixteen distinct patterns, Lean also verifies the full passage from boundary measures to permanence.

*Zero coefficients in the terminal and coupled families.* When the inhibitory feedback coefficient in the matrix of @app-terminal60 vanishes, the species-4 population on face 57 still exceeds its value on face 60. When either of two base coefficients in the matrix of @app-coupled-input-extensions vanishes, the source and middle comparisons retain a strict gain. The supplementary directory `continuation/downward-review-2026-11-29` gives the proofs at zero in `terminal/PROOF.md` and `coupled/PROOF.md`, respectively. Checking all 1,936 selected subsets across 56 live roots uses these inequalities 83 times and settles 11 further classes.

*Deletion-minimal families.* The coupled-source proof controls a positive input from species 1 to species 3. The distinct-community proof combines two source faces that differ only in species 0. The terminal proof treats a positive input from species 4 to species 2. For 20 further classes the feasible-support and mixture inequalities have no solution on any surviving branch. Complete coverage of the occupied boundary supports with these arguments and the finite certificates in the supplement proves permanence for 25 more classes that were minimal under edge deletion. The local proofs and census replay are in `continuation/minima-2026-11-29`.

*Three optional-arc cubes.* The same terminal estimate applies with either or both of two further inputs present, and the coupled estimate permits its three optional coefficients to vanish independently. Literal matrix matching and complete root coverage certify seven more classes in these two families. In a third cube, grouped arithmetic certifies 12 classes. The remaining 15 each have the same five-support selection in host coordinates. Shifting mixture weight between two nested supports balances one growth row while preserving saturation. Applying the resulting resident-weighted identities at all 150 occurrences closes the third cube. The supplement gives the canonical representatives and replay in #raw("continuation/cube-replay-2026-11-29").

*Two further five-support families.* In seven classes a change of growth row or a face-dependent substitution for one coefficient extends the five-support inequalities. The additional term at the last face has a known positive sign, so dropping it gives a necessary inequality. The supplement checks these substitutions, the weak growth boundary, and all remaining selections. Grouped arithmetic also settles one further class in H02. See #raw("continuation/frontier-2026-11-29").

*A shared input in H04 and H12.* At a community where one of two species is resident and the other has nonpositive growth, cancelling their common input proves a strict ordering of their intrinsic growth offsets. A comparison of their log abundances then excludes the opposite resident configuration on the restricted boundary attractor. This removes 28 candidate cycles and, together with the arithmetic checks, settles three classes. In H04 an exact physical mixture on four communities has negative mean growth in every row. The dynamical comparison excludes one of those communities. See #raw("continuation/driver-order-2026-11-29").

*Pooled sources in B01.* The 24 classes represent 17,280 labelled graphs. For 17 classes a pooled-source inequality excludes 595 candidate mixtures and the finite rules exclude 56 more. For four classes with a positive input to the second row, a separate pooled inequality excludes 40 mixtures, each with one terminal face. The three remaining classes use existing arithmetic exclusions. The scanner and certificate checker reproduce 1,291 obligations, including 588 real-arithmetic queries checked by Z3 and proof-checking cvc5. Lean proves the two local pooled exclusions. The class verdicts also use the boundary-component argument and exhaustive rooted replay. See #raw("continuation/b01-verification-2026-11-29").

#pagebreak()
= What the return tests decide

The return tests supply positive certificates for a set of 680 strongly connected classes with 11 to 16 interactions. In the computational proof these certificates complete the census argument for the global criterion. A six-species graph is qualitatively permanent precisely when it passes the cycle test and avoids the 49 signed obstructions. An embedding preserves each specified edge and its sign, allowing additional edges. Independent proofs for one graph contribute one class to the census.

Can a boundary invasion cycle use only species from one proper face throughout its itinerary in these 680 classes? A cycle of that kind would use at most five of the six species. Enumerating the proposed itineraries and propagating the signs of principal minors leaves 74 such candidates across 41 graphs. The common ordering of the abundances and their contributions to the growth equations excludes all 74. Hence a cyclic itinerary, if realized on any of these 680 graphs, must involve all six species across its nodes. Each individual node still lies on the extinction boundary. A full-carrier cycle need not attract, and identifying its carrier alone does not give a permanence verdict.

*Why the component matters.* Two integer systems with 11 and 12 interactions illustrate the difficulty. In each, the positive equilibrium $(1,1,1,3,1,4)$ is the mean of six feasible boundary equilibria with strictly positive rational weights, so all six mean invasion rates vanish. Yet each strict-gain graph on 22 feasible proper supports is acyclic, proving permanence. Thus zero mean boundary growth alone does not disprove permanence: actual limiting dynamics must connect the communities. The #source("GLOBAL-SATURATION.md")[examples] and #source("global-saturation-control.json")[data] give the matrices, six masks, integer masses and topological orders. A #source("check_global_saturation.py")[checker] verifies all 82 edges in each graph.

#pagebreak()
= Recognizing a five-species obstruction after a fast-species reduction

The negative test itself needs only twelve reference diagrams. Start with one of the four five-species motifs. Match its arcs directly, or route some arcs that all share a source or all share a target through the sixth species. The product of the two signs on each routed path must equal the prescribed sign. Also test direct containment of the eight six-species diagrams $N_1,N_2,T_1,T_2,F_1,F_2,C_1,B_1$. This detects exactly the 49 known minimal obstructions and their admissible hosts. To see the equivalence, retain the matched direct arcs and the two-edge paths for the other arcs. They form one of the signed relay constructions on the original motif. Conversely, tracing the paths through the new vertex recovers that motif from every relay construction. Admissibility passes to the retained arcs. The independent enumeration removes four of the 41 relay candidates and leaves 37 minimal ones, including #raw("M1-out2-5-pos") from @relay-witness. The compact classifier returns the motif, the vertex map and the routed arcs as a witness.

The same rule characterizes a singular limiting construction. Fix any admissible six-species sign matrix. Choose one fast species and eliminate it algebraically. The resulting five-species matrix is $H+b c^top$, where $H$ is the slow block, $b$ its inputs from the fast species and $c^top$ the fast species' inputs from the slow block divided by the magnitude of its negative diagonal. All choices of magnitudes respect the fixed graph.

*Theorem.* Such effective matrices can converge entrywise to a matrix having exactly one of the four five-species motif sign patterns if and only if the six-species graph contains one of those motifs directly or through the single relay above. The magnitudes of the spokes may tend to zero or infinity. In particular the 37 irredundant relay obstructions exhaust this construction beyond direct motif containment.

*Proof.* For sufficiency use the explicit star lift of the motif, or a decoupled sixth species for a direct match. Add any extra host arcs with magnitudes tending to zero. For necessity fix a target motif and a labelling. A nonzero target entry must have the sign of the direct term or of $b_i c_j$. If a nonzero target has the opposite sign to the direct term, or the direct term is absent, $abs(b_i c_j)$ must stay bounded below. If either the direct term vanishes identically or it agrees in sign with the product, the product is bounded above at every bounded target, and tends to zero at a zero target.

For each existing pair of spokes, express these comparisons between $abs(b_i)$ and $1/abs(c_j)$. The product of the ratios around a cycle equals one. Hence if one tends to zero, the others cannot all stay bounded. The finite check starts from the 617 maximal strongly connected admissible graphs avoiding the four motifs and their relays. Across all #num(1776960) choices of host, labelling and motif, the entry signs exclude #num(1776012) and a cycle of comparisons excludes the remaining 948.

Every strongly connected avoiding host extends to a maximal one. Any sequence on the smaller host can be extended by choosing each added magnitude sufficiently small at each index to change the effective matrix by less than $1/n$ in each entry. A feasible target has a strongly connected five-species support. Its arcs lift to paths through the slow vertices or the fast vertex. If a connecting path uses the fast vertex, all six vertices are strongly connected. Otherwise all required motif signs occur directly. This exhausts the reducible case. Lean checks the ratio-chain bound and the contradiction in the limit. For completeness the comparison graph also characterizes the existence of some finite target with specified signs in arbitrary dimension. Contract its strongly connected components. If no directed cycle uses a strict edge, the height of a component can be taken to be the maximum number of strict edges on a path ending there. Heights are weakly increasing on edges and strictly increasing on strict edges. Use heights $h_i$ for $abs(b_i)$ and $k_j$ for $1/abs(c_j)$, orienting an edge from the height required to be smaller to the height required to be larger. Assign the magnitudes $t^(h_i)$ and $t^(-k_j)$ to the respective spokes, with $0<t<1$. A bounded product then has exponent $h_i-k_j>=0$, a product bounded below has exponent at most zero, and a vanishing product has positive exponent.

Once the spokes are fixed, each direct entry can be chosen independently. Without a direct term the product alone has the required limit by its sign and exponent bounds. Without a product, give the direct entry its signed unit magnitude for a nonzero target and magnitude $t$ for a zero target. Use the same choices for a direct term with the same sign as the product. For opposite signs write $v=b_i c_j$. To obtain zero, take the direct term $-v$. For a target of the direct sign take $L-v$ with $L$ the signed unit of that sign. For a target of the product sign take $L-v$ with $L$ half the signed unit of the product: the lower-bound comparison gives $abs(v)>=1$, ensuring the direct term has its prescribed sign. The entrywise limits have exactly the requested signs. This construction concerns the existence of a target; specifying every target magnitude can impose further equalities.

#pagebreak()
= A complete rule from reciprocal interactions

Join two species by an undirected edge if both directed interactions are present. In an admissible graph such a pair has one positive and one negative interaction. The resulting undirected graph is a forest. An undirected cycle would give two directed cycles in opposite orientations. Together their arcs contain one negative sign per undirected edge, whereas each direction must contain exactly one.

*Theorem.* Suppose the reciprocal forest contains no two-edge path on three species disjoint from an edge on two other species. The six-species system is qualitatively permanent if and only if its signed graph passes the cycle test, avoids the four five-species motifs both directly and through a single relay as above, and avoids $T_1,T_2,F_1,F_2,B_1$. This applies at every interaction count. If no two reciprocal pairs are vertex-disjoint, the five extra tests can all be dropped. For example, when every reciprocal interaction involves the same species, the cycle test and the direct-or-relayed five-species motifs give the entire answer.

*Proof.* The unsigned reciprocal graph of a signed subgraph embeds in that of its host. Among the eight six-species reference diagrams, $N_1,N_2,C_1$ already contain the specified path and the disjoint edge. Each of the other five contains two vertex-disjoint reciprocal pairs. Consequently the negative tests reduce to exactly the ones stated. For sufficiency, reconstruct the reciprocal graph of each strongly connected class in the complete signed census. Among admissible classes without the path and disjoint edge, #num(605644) have positive certificates and #num(64121) have negative certificates. None is undecided. In the subclass without disjoint reciprocal pairs the counts are #num(372166) and #num(21945). The component theorem already decides every reducible graph. A separate program recomputes both subdivisions from the strong export. Thus any further six-species obstruction must contain the path and disjoint edge on five distinct species.

A recurring configuration at eleven interactions is a reciprocal tree with one further one-way arc. The five edges of the tree account for ten directed interactions. The three cases settled in @app-eleven and @app-five have this form.

One such family admits a shorter answer. Suppose the reciprocal tree is a path through all six species and the one-way arc joins its endpoints. Then the cycle test alone is necessary and sufficient for qualitative permanence. Order the vertices along the path so the extra arc closes the forward cycle. Exactly one of its six arcs is negative. The two-cycle tests force the signs in the reverse direction along the path, giving just six cases. Count the possible negative arcs starting at the first tree edge. In positions one through three the resident-prefix templates give positive certificates. Positions four and five use successive invasion with four and five remaining species, respectively. With the chord itself negative the pattern is a generalized food chain [1]. The reciprocal graph verifier reproduces the six certificates directly. The same six signings illustrate the distinction from [22]. Give the six forward cycle arcs magnitude 4 and the five reverse arcs magnitude $1/4$. Set the diagonal to $-1$ and $r=-A bold(1)$, so $bold(1)$ is a positive equilibrium with Jacobian $A$. In every case the fifth Hurwitz determinant is $-3757521208$. A matrix with spectrum in the closed left half-plane would have nonnegative Hurwitz determinants, by shifting it slightly to the left and taking a limit. Thus these permanent systems have an unstable positive equilibrium and cannot be Volterra–Lyapunov stable.

#pagebreak()
*How strong must the extra interaction be?* Fix a reciprocal tree and a one-way arc from species $v$ to species $u$. Write $a_i=-A_(i i)>0$. Along the tree choose positive weights $d_i$ satisfying $d_i A_(i j)=-d_j A_(j i)$. Starting with one weight and traversing the tree determines the others. Write
$ gamma = (d_u A_(u v)^2)/(4 d_v a_u a_v), quad h_(i j) = abs(A_(i j) A_(j i))/(a_i a_j). $
These dimensionless quantities are unchanged by rescaling the population coordinates. The balance of reciprocal interactions on a tree and the strict bound $gamma<1$ for a single unbalanced loop are instances of Solimano and Beretta's Lyapunov calculation [20, Eq. (5)]. Several simultaneous cuts give a larger region in which every positive trajectory converges to the positive equilibrium.

*Proposition.* Suppose the system has a positive equilibrium $z$. On the tree path from $v$ to $u$ choose a matching $M$, meaning any set of edges with no common endpoint. Partition it into the endpoint edges $E$, which meet $u$ or $v$, and the internal edges $I=M without E$. Put $S(h)=(sqrt(h+1)+1)^2/h$. Every positive trajectory converges to $z$ whenever
$ gamma < product_(e in E) (1+1/h_e) product_(e in I) S(h_e). $
This is the optimal supremum for this matching and block decomposition. The equality case is not included. Since $S(h)>1+4/h$, it strictly strengthens the elementary choice $product_(e in M)(1+1/h_e)$ whenever an internal edge is used. Every counterexample must satisfy the reverse weak inequality for every matching. The empty matching recovers the balanced-weight bound.

*Proof.* For each selected edge $e$, cut it and multiply the weights on the component containing $v$ by a number $s_e>1$. If $C_e(v)$ denotes the source-side component, the new weights are $d'_i=d_i product_(e in M: i in C_e(v)) s_e$. They form the diagonal matrix $D'$. Only the selected tree edges and the chord contribute mixed terms to $-y^top D' A y$, with $y=x-z$. This quadratic form is the negative derivative of the Volterra function $sum_i d'_i (x_i-z_i-z_i log(x_i/z_i))$. Normalize every diagonal of the form to one by scaling its coordinate. The square of the normalized symmetric entry at a selected edge equals
$ q_e = h_e (s_e-1)^2/(4 s_e). $
Indeed the two original weighted coefficients cancel, and their modified weights differ by the factor $s_e$ across that cut. The corresponding square for the chord is $gamma/(product_(e in M) s_e)$, since every cut separates its source from its target.

Each selected edge internal to the path and disjoint from the chord is a separate two-coordinate block. It is positive definite if $q_e<1$. At a selected edge touching the chord, completing the square in the outside coordinate leaves $1-q_e$ on the chord endpoint. The matching condition makes these eliminations independent. The final two-coordinate block is positive definite if both endpoint diagonals are positive and
$ gamma < (product_(e in M) s_e) product_(e in M_"end") (1-q_e), $
where $M_"end"=E$. For an internal edge, $q_e<1$ holds exactly when $1<=s_e<S(h_e)$. Indeed $h(S-1)^2=4S$, and
$ (S-1)(4s-h(s-1)^2)=(S-s)(4+h(s-1)(S-1)). $
The second factor is positive for $s>=1$. Thus the internal factor has supremum $S(h_e)$, approached by strict cuts. At an endpoint the factor is $s_e(1-q_e)=s_e-h_e(s_e-1)^2/4$, with attained maximum $1+1/h_e$ at $s_e=1+2/h_e$. Choose these endpoint maxima and internal cuts sufficiently close to their suprema. Continuity of the finite product preserves the strict inequality for $gamma$, while all blocks remain positive definite. This proves the bound and its optimality within the chosen block decomposition. The Volterra function has compact sublevel sets in the positive orthant and strictly negative derivative away from $z$. The invariance principle gives convergence. Lean verifies the internal threshold, the exact iff and existence of strict cuts approaching it.

#pagebreak()
*A bound from the entire directed cycle.* In the same tree and chord let $k$ be the number of species on the directed cycle, let $P$ be its reciprocal path, and assume the product of the directed cycle signs is negative. Form the loop gain $L$ by multiplying $abs(A_(i j))/a_i$ along its directed arcs $j arrow.r i$. Set $t_* = 1/(2 cos(pi/k))$. For a positive equilibrium, the following strict inequality guarantees convergence from every positive initial condition:
$ L < 2 t_* product_(e in P) (sqrt(h_e+t_*^2)+t_*). $
This test allows arbitrary weights on branches away from the loop. As all $h_e$ tend to zero its threshold tends to $sec(pi/k)^k$, the classical diagonal-stability threshold for a one-way negative cycle [21]. Here we give a sufficient estimate when the reverse interactions are present. Lean checks the scalar identity that determines the weight across a cut, including the strict lower estimate on that weight.

*Proof.* For $t>0$ set
$ s_e(t)=(sqrt(1+t^2/h_e)+t/sqrt(h_e))^2. $
Multiply each vertex weight $d_i$ by the product of $s_e(t)$ over the path cuts whose source-side component contains $i$. The calculation above now gives normalized symmetric entries of magnitude $t$ throughout the path, since $h_e(s_e-1)^2/(4s_e)=t^2$. The chord entry has squared magnitude $gamma/(product_e s_e(t))$. There is a unique $t>0$ for which this also equals $t^2$. Indeed $t^2 product_e s_e(t)$ increases continuously from zero to infinity.

On a cut, the weighted term pointing toward the source side is increased. Its sign therefore gives the sign of the symmetric interaction remaining on that tree edge. Together with the chord these are exactly the signs along the unique long directed cycle. All branch terms cancel. The normalized negative quadratic form on the cycle has matrix $I-t W$, where $W$ is the symmetric adjacency matrix of a cycle with negative sign product. Changing coordinate signs makes all edges positive except the closing edge. For the signed cyclic shift $U$ we have $W=U+U^top$ and $U^k=-I$. Its Fourier modes have angles $(2j+1)pi/k$ for $j=0,...,k-1$, giving $lambda_max(W)=2 cos(pi/k)$. The quadratic form is positive definite when $t<t_*$. Equivalently $gamma<t_*^2 product_e s_e(t_*)$. Multiplying the balance equations along the path gives $L^2=4 gamma product_e h_e$, which yields the stated test. The Volterra function gives global convergence as above. The tree-cut and equalized-cycle estimates are complementary sufficient conditions.

In particular, failure of permanence requires $4 gamma> product_e (1+1/h_e)$. Indeed $4t_*^2>1$ and $s_e(t_*)>1+4t_*^2/h_e$ for finite positive $h_e$. This also gives necessary inequalities on the sums of the logarithms of the interaction magnitudes.

For example, take the tree entries to have unit magnitude, put $a_i=1$, choose the chord magnitude $5/2$, and set the growth rates so that $z$ is the all-ones vector. Then $gamma=25/16$ and $h=1$ on every path edge. The endpoint cut proves convergence for this realization of every such diagram. On a path with at least three edges the two endpoint cuts can also be selected together. They certify convergence for chord magnitude $7/2$, for which $gamma=49/16<4$. The sign-pattern question also quantifies over arbitrarily large chord magnitudes. Lean verifies the two-coordinate quadratic estimate and the optimizing scalar identity for an endpoint cut. The tree decomposition and convergence argument are given above.

#pagebreak()
= Attraction toward a homogeneous invariant hyperplane
#set text(size: 11.45pt)
#set par(leading: 0.55em, spacing: 0.65em)

Suppose $A_(i i)<0$ and no pair of species inhibits one another in both directions. Let $P(x)=sum_(i in J) alpha_i x_i$ define an invariant hyperplane that meets the positive orthant. Each listed coefficient is nonzero and both signs occur. Plank studied invariant-hyperplane dynamics [13], and Figueiredo and Rocha Filho studied attraction basins for invariant surfaces [14]. Under the stated interaction signs, every positive equilibrium belongs to the hyperplane in any dimension. Along a positive trajectory the ratio of the two positive sums defining the hyperplane moves monotonically toward one. Every bounded positive forward trajectory approaches the plane in absolute distance. A positive lower bound on both sums gives exponential decay of their relative difference.

*Proof.* Tangency on the hyperplane implies the polynomial identity $dot(P)=h(x)P(x)$ with $h(x)=a+sum_j ell_j x_j$. Comparing coefficients gives $r_i=a$ for $i in J$, $ell_i=A_(i i)$ on $J$, and $A_(i j)=ell_j$ for $i in J$, $j in.not J$. The mixed coefficients make $K_(i j)=alpha_i(A_(i j)-ell_j)$ skew-symmetric on $J$. These are the linear Darboux polynomial conditions of van der Kamp [12]. If $alpha_i>0$ and $alpha_j<0$, then $K_(i j)>0$. Indeed $K_(i j)<=0$ would imply both $A_(i j)<=A_(j j)<0$ and $A_(j i)<=A_(i i)<0$.

Let $U=sum_(alpha_i>0) alpha_i x_i$ and $V=-sum_(alpha_i<0) alpha_i x_i$. The within-group terms cancel by skew-symmetry. Both derivatives have the same extra term,
$ U'=h U+E, quad V'=h V+E, quad E=sum_(alpha_i>0,alpha_j<0) x_i K_(i j) x_j>0. $
At a positive equilibrium, the first equation gives $h=-E/U<0$, and subtracting the second gives $U=V$. Along a positive trajectory,
$ (log (U/V))'=-E/(U V) (U-V). $
The coefficient $E/(U V)$ is a weighted mean of the constants $K_(i j)/(alpha_i abs(alpha_j))$ on the two groups. Their minimum $kappa$ is positive. When $U>=V$, the relative difference $(U-V)/U$ has derivative $-(E/U)(U-V)/U$, with $E/U>=kappa V$. The sign of $U-V$ is preserved by $P'=h P$. Interchanging the groups gives the other ordering. Hence the initial relative difference is multiplied by at most $exp(-kappa integral_0^t min(U(s), V(s)) dif s)$, with a rate depending on the coefficients and the time spent at positive abundances.

For absolute convergence, order the two sums as $L>=S>0$ and let $Q=L/S-1$. Then $Q'=-E(L-S)/S^2<=-kappa(L-S)$. Hence $integral_0^t (L-S) dif s <= Q(0)/kappa$ for every $t$. On a bounded orbit the derivative $(L-S)'=h(L-S)$ is bounded. A nonnegative integrable function with bounded derivative tends to zero: peaks of fixed positive height would give disjoint intervals of fixed positive area. Since the distance to the plane is $abs(U-V)/norm(alpha)$, it tends to zero.

*Parity of the support.* Suppose $A$ is nonsingular and $z$ is a positive equilibrium. The resident equations on $J$ give $K z_J=-h(z) alpha_J$. Since $h(z)<0$, the coefficient vector belongs to the image of $K$. If $K v=0$, skew-symmetry gives $v dot alpha_J=0$. The linear combination of full rows with weights $alpha_i v_i$ vanishes: the common term has factor $v dot alpha_J$, and the other entries form $v^top K=0$ on $J$ and zero outside. Nonsingularity of $A$ forces $v=0$. An invertible real skew-symmetric matrix has even dimension, so the number of species occurring in the hyperplane is even.

#pagebreak()
= Invariant affine and multiplicative relations in the return-test classes

The following results concern the 680 patterns covered by the return tests. Fix a realization with a strictly positive equilibrium. We first identify all possible invariant affine hyperplanes meeting the positive orthant.

Write $P=b+sum_(i in J) alpha_i x_i$ and $dot(P)=(a+ell dot x)P$. If $b!=0$, the constant term gives $a=0$, and the coefficient of $x_j$ gives $ell_j=0$ for $j in.not J$. Comparing $x_i x_j$ for $i in J$ and $j in.not J$ then gives $A_(i j)=0$. Strong connectivity forces $J$ to contain all six species. Square terms give $ell_i=A_(i i)$ on $J$. For every pair in $J$ with coefficients of the same sign, comparison of the mixed term requires
$ abs(alpha_i) A_(i j)+abs(alpha_j) A_(j i)
=abs(alpha_i) A_(j j)+abs(alpha_j) A_(i i)<0. $
Thus some interaction between them must be negative. Every matrix in this 680-class set contains three species with no negative interaction between any pair. Two of their coefficients have the same sign. This contradicts the inequality, as does a direct test of all 21,760 full-support sign assignments across the census. This rules out $b!=0$.

When $b=0$, the parity theorem excludes odd support size. The external-column and negative-pair tests exclude supports of size four and six in the census. The remaining possibility is a proportional pair $x_j=c x_i$, with $c>0$. Precisely 133 of these patterns permit such pairs for suitable coefficients. Checking all #num(10200) choices of a graph and a pair gives 140 compatible pairs and 139 five-species quotient patterns up to relabelling. Each has negative diagonal and a positive permanence certificate. The full equilibrium lies on the plane, so a positive trajectory confined there eventually stays a uniform distance from extinction.

*Several multiplicative constraints.* In any dimension let $W$ have rank $k>0$, assume $A$ is nonsingular, and suppose the positive set $S={x: W log x=b}$ is nonempty and invariant. Logarithmic coordinates and invariant compatibility classes also occur in the work of Rojas La Luz, Yu and Craciun [15]. Here invariance of this single set gives $W(r+A x)=0$ on $S$. The affine solution space of these equations has dimension $d=n-k$.

Write $x_i=c_i exp(m_i dot t)$ on $S$, where $t in RR^d$, $c_i>0$, and the rows $m_i$ come from a basis matrix for the nullspace of $W$. Suppose there are $s$ distinct nonzero rows. The corresponding exponentials and the constant function are linearly independent: restrict to a generic line in parameter space and differentiate at zero to obtain a Vandermonde matrix. Each exponential multiplies a nonzero vector supported on its own coordinate block. The affine hull of $S$ thus has dimension $s$. The rows span $RR^d$, so $d<=s<=d$. The $d$ distinct nonzero rows are independent, and their exponentials range freely over all positive block values. Coordinates within each block are proportional, and zero rows give fixed coordinates. In particular $S$ fills the positive part of its affine hull. The ambient positive equilibrium belongs to it.

The restricted equations have $d$ variables. Fixed coordinates shift the intrinsic rates. In each variable block a row has no positive input from within that block, since positive edges cannot form a cycle. Its weighted row sum gives a strictly negative quotient diagonal. Lifting each quotient cycle along signed predecessors gives the cycle condition as in Section 16. If $1<=d<=4$, the low-dimensional rule gives permanence. If $d=5$, the affine hull is an invariant hyperplane and the preceding quotient check applies. If $d=0$ the set consists of the positive equilibrium. Thus in all 680 classes examined here a positive trajectory confined to any proper invariant set defined by linear equations in the log abundances eventually stays away from extinction.

#pagebreak()
= Permanence beyond the invariant plane

*Theorem.* Fix coefficients realizing any of the 680 patterns in the preceding section, and suppose the system has a positive equilibrium. If it admits an invariant affine hyperplane meeting the positive orthant, then a common compact subset of the positive orthant eventually contains each positive trajectory. Its entry time may depend on the initial state. This gives a result for all initial populations at the specified parameter values. A sign-pattern verdict would require the conclusion at every allowed choice of parameters.

By the preceding section the plane is $x_j=c x_i$ with $c>0$. Let $P=x_j-c x_i$ and let $y$ be the five coordinates left after deleting $x_j$. The exact projected per-capita equations have the form
$ (log y)'=s+B y+beta P. $
The full model has a compact absorbing set. The hyperplane estimate gives $P(t)->0$ and $integral_0^infinity abs(P(t)) dif t<infinity$. The full orbit's omega-limit set lies in the plane, where its projection is compact, invariant and internally chain transitive for the quotient flow.

There are three kinds of quotient certificate. For 120 of the 139 patterns the strict-gain invasion graph on feasible proper supports is acyclic. If the entire limit set were on the quotient boundary, internal chain transitivity and the boundary Morse decomposition would put it in a single compact resident set on support $S$. Resident populations are then bounded below on the full trajectory's tail and all missing populations tend to zero. Integrating the projected logarithms and dividing by time shows that the mean densities converge to the unique equilibrium on $S$. The P-matrix property and positive full quotient equilibrium give a strictly positive missing-species invasion rate there. Its log abundance would grow linearly, contradicting boundedness.

For 13 patterns, successive strict mean-growth certificates give persistence of the required resident species and then of the remaining block. At each stage consider the part of the limit set where the next coordinate or weighted product is zero. Every invariant probability there gives strictly positive mean log growth. Compactness gives a common time interval with a strictly positive integrated gain. Finite-time continuity extends it to nearby full states, where the projected coordinates have the additional term $beta P$. On a time grid the product increases whenever small, and a bounded log derivative controls changes between grid points. This yields positive lower limits through all certified stages. When at most two coordinates remain, apply the positive-equilibrium P-matrix pair test to the Schur complement. For three coordinates, enumerate the simple paths through the known residents: if no triangle can have three negative entries, the triple criterion applies. For four, form each possible sign at an effective entry from the simple-path expansion, allowing zero when both signs occur; every resulting signed matrix has an admissible four-species invasion order. These tests cover the terminal branches of the 13 certificates. The support-wise growth implication on a driven system is proved in @scc-mean-test and @scc-small-blocks.

For the six diagonally stable quotients, all positive full trajectories converge to the equilibrium. If $z$ is the positive quotient equilibrium, take the usual weighted relative entropy $V=sum_i d_i (y_i-z_i-z_i log(y_i/z_i))$. Its derivative is at most $-a norm(y-z)^2+C abs(P)$ on the absorbing region, with $a>0$. The error is integrable. Hence the squared distance is integrable, and bounded derivatives give uniform continuity and convergence to zero. The relation $P(t)->0$ restores the sixth coordinate.

In the first two cases the limit set meets the quotient interior. Quotient permanence and compact absorption give a compact interior attractor that attracts compact subsets of the interior [8]. An internally chain transitive limit set meeting its basin lies in this attractor. Its common positive lower bounds, together with $P(t)->0$, give ultimate bounds for all six populations independent of the initial state.

#pagebreak()
= Growth along returns to the extinction boundary

A positive trajectory that repeatedly approaches a boundary community carries more information than its average growth inequalities. Fix its coefficients, and write $g_i(x)=r_i+(A x)_i$. If $x(T_n)->u$ along times $T_n->infinity$, the mean of $g_i$ on $[0,T_n]$ is
$ (log x_i(T_n)-log x_i(0))/T_n. $
This has upper limit at most zero for every species, by compact absorption. It tends to zero whenever $u_i>0$. The time averages of all growth rates have a common subsequential limit, obtained by taking a weak limit of the occupation probabilities. Translating the interval by a fixed time changes the average of a bounded observable by a quantity tending to zero, so this probability is invariant. Different return points can give different probabilities.

*Uniform boundary criterion.* Suppose permanence fails. There is a nonempty compact invariant, internally chain transitive set $K$ in the boundary with the following property. For *each* $u in K$ there is an invariant probability $mu_u$ supported on $K$ such that
$ integral g_i dif mu_u <=0 quad "for all" i, quad integral g_i dif mu_u = 0 quad "whenever" u_i>0. $

_Proof._ Put $rho(x)=min_i x_i$. If all interior orbits had $limsup rho(x(t))>delta$ for a common $delta>0$, they would also have a common positive eventual lower bound. Indeed, failure of that lower bound gives arbitrarily deep late excursions from $rho=delta/2$ to $rho<1/n$. Take the last crossing of $delta/2$ before each low point, after entry into a common compact trapping region. The time between crossing and low point tends to infinity since the log growth rates are bounded. A limit of crossing points has every species positive and its entire forward orbit satisfies $rho<=delta/2$, a contradiction. Thus some interior trajectory for each $n$ has omega-limit set $Omega_n$ contained in $rho<=1/n$.

Pass to a Hausdorff limit $Omega_n->K$ inside the compact attractor. Invariance passes to the limit. Each omega-limit set is internally chain transitive [17]. This property also passes to the limit: split the times in each chain into lengths between $T$ and $2T$ and use uniform continuity of the flow on that compact time interval to move the chain points into $K$. It follows that $K$ lies in the boundary. Given $u in K$, choose $u_n in Omega_n$ tending to $u$. Start the $n$th trajectory sufficiently late that its subsequent distance to $Omega_n$ is below $1/n$. Choose a further visit within $1/n$ of $u_n$, with duration $T_n>n(1+max_i abs(log x_i(0)))$ from this new start. Integration of the log equations again yields the claimed upper bounds and equalities. The occupation probabilities of these segments concentrate on $K$, since the entire segment lies within $1/n+d_H(Omega_n,K)$ of it. A weak limit gives the required $mu_u$. $square$

#pagebreak()
= Testing a connection in a boundary component

Assume every proper facet has the resident Morse decomposition of Section 10. Every complete orbit on the boundary is then either in a compact resident set or connects two such sets in a common facet. Its positive coordinates include the union of the resident species at both ends. For an internally chain transitive $K$ as above, form a graph from the resident sets it meets, using only connecting orbits in $K$. If $K$ lies in one resident set, every invariant probability there has the mean densities of that support's equilibrium. Some absent species invades strictly by the P-matrix property, contradicting the upper bounds.

Otherwise the graph inside $K$ is strongly connected. To see this, restrict each facet decomposition to its intersection with $K$ and order its resident sets by the actual connecting orbits there. Each component of the graph in $K$ cuts out an interval in this order: every directed path between two of its vertices stays in the component. The union of the interval’s resident sets and connecting orbits is compact [18, Section 1]. For each component take the finite union of these compact intervals over facets. These unions are disjoint, and every remaining orbit in $K$ connects two unions in the acyclic component order. They therefore form a Morse decomposition of $K$. Internal chain transitivity places $K$ in a single component. The proper-face analysis excludes homoclinic connections outside a resident set. Consequently there is a directed cycle of actual connections, and every ergodic probability on $K$ belongs to a resident support in that component. The last assertion also follows from recurrence: on a connecting orbit the forward limit lies in its target resident set.

Fix such a cycle, and use its necessary growth signs to bound the possible supports of the component as in Section 18. At a point of a connection $S->T$ the return criterion requires a mixture of equilibrium growth vectors with nonpositive entries and with zeros at every species in $S union T$. These are necessary conditions even if additional species are present on the connecting orbit. Given a proposed set $V$ of supports of positive mass, write $G_(i J)=d_J lambda_i(J)$, where $d_J>0$ is its principal determinant. A vector $p$ may have arbitrary entries on the return species and must have nonnegative entries elsewhere. If $p^top G$ is nonnegative on all columns of $V$ and strictly positive on one of them, then no mixture with precisely this positive support can represent the return. Indeed its weighted sum would be both nonpositive and strictly positive. One such certificate for every nonempty $V$ rules out the connection. If these exclusions leave no possible directed cycle for any realized choice of a root cycle, the boundary criterion implies permanence.


*Application.* Two of the deletion-minimal cases with thirteen interactions have canonical masks
#raw("663918c20:440900400") and #raw("663998420:440900400"). The colon separates the masks for present arcs and negative arcs. The return test certifies both. In one branch of the first, the forbidden connection would carry species 1, 3, 5, and 6. Use support labels $sum_(i in S) 2^(i-1)$, with species numbered from one. For the active supports $18,33,52,56$, take rows $1,3,4$ and the cofactors of columns $18,33$. Their products with these two columns vanish. Signed expansion gives a strictly positive product with column $52$ and a nonnegative product with $56$. Only row 4 needs a nonnegative weight. This contradicts a return mixture with all four masses positive. Across the two classes the verifier covers ten possible root cycles, including all alternatives for which support masses vanish.

#pagebreak()
= Covariance of community equilibria

Fix the supports carrying positive mass in a proposed boundary mixture. Regard their feasible equilibrium vectors as the finitely many values of a random vector $Y$ with those masses. Set $L=r+A Y$. On each support and for each species $i$, either its population or its growth rate vanishes. Hence $Y_i L_i=0$. If all mean growth rates are nonpositive, then
$ 0 <= -bb(E)[Y_i] bb(E)[L_i]
  = op("Cov")(Y_i,L_i)
  = A_(i i) op("Var")(Y_i) + sum_(j != i) A_(i j) op("Cov")(Y_i,Y_j). $
The random vector consists of the *equilibria* of communities, including communities whose resident dynamics oscillate. The reduction is valid because every invariant probability on a compact resident set has the growth rates of its support equilibrium.

Whenever $Y_i$ varies, its variance is positive. The negative diagonal term must therefore be offset by some $j!=i$ for which $A_(i j) op("Cov")(Y_i,Y_j)>0$. This forces $Y_j$ to vary too. The identity $A(y^S-y^T)=lambda(S)-lambda(T)$ restricts which orders the abundance coordinates can have at two supports. Two species with interactions of opposite signs cannot both provide the required positive term to one another, since covariance is symmetric. Repeating the necessity for every variable species gives a finite test.

The signs can often be determined without computing any equilibrium magnitudes. For independent samples $Y,Y'$,
$ 2 op("Cov")(Y_i,Y_j)=bb(E)[(Y_i-Y'_i)(Y_j-Y'_j)]. $
If two species never appear together on the proposed supports and both appear somewhere, their covariance is strictly negative. More generally, forced orderings between their equilibrium abundances bound the signs of the pairwise products. Discard a sign choice when any variable species has no possible positive incoming term. A search over the remaining signs is a proof when every branch yields such a contradiction. When there is just one support, a strictly positive invader exists by the P-matrix property. Different supports necessarily make some species vary. The covariance test and the earlier positive-growth certificates together resolve five classes, four of them deletion-minimal with eleven interactions.

*Two-community obstruction.* A nonpositive mixture of two distinct feasible community equilibria is impossible for every system for which $-A$ is a P-matrix. Write the masses as $p,1-p$, where $0<p<1$, and put $v=y-z$ for the difference between the equilibria. The covariance is $p(1-p) v v^top$. Resident complementarity at both equilibria gives, for each species $i$,
$ p(1-p) v_i (A v)_i = -overline(x)_i f_i(overline(x)) >= 0 $
under the proposed nonpositive mean growth. The sign characterization of a P-matrix supplies an $i$ with $v_i(-A v)_i>0$, a contradiction. The same argument excludes any finite mixture with covariance $c v v^top$ for $c>0$ and $v!=0$. Thus a saturated mixture of distinct feasible equilibria must vary in at least two independent abundance directions. Both conclusions have Lean proofs.

#pagebreak()
= Comparing abundances and growth rates

For a fixed realization combine six abundance observations and six growth observations into a single column $H(x)=(x,r+A x)$. Every difference satisfies
$ H(x)-H(y)=G(x-y), quad G=mat(I; A). $
Here $G$ stacks the identity above the interaction matrix. This relation applies to any two resident equilibria, the positive full equilibrium, and the mean abundance vector of a proposed return mixture. All of them use the same interaction matrix.

Choose seven of the twelve observations and write $B$ for the corresponding seven rows of $G$. Delete row $j$ to form a square matrix $B_(hat(j))$, keeping the other rows in order. With one-based row indices let $c_j=(-1)^(j-1) det B_(hat(j))$. Then $sum_j c_j (B d)_j=0$ for every $d$. Indeed, appending a copy of any column of $B$ as its first column gives a zero determinant. Expanding in that column shows that $c^top B=0$. In particular, a proposed ordering of the observations is impossible if all seven products have one weak sign and at least one is strict. The relation remains valid when some observations coincide or some minors vanish.

For an endpoint on a connection, require zero growth in every present coordinate as above. For a mean formed with strictly positive masses, its value in each observation lies between the smallest and largest contributing values; it lies strictly inside this interval whenever those values differ. Include the zero coordinates and growth rates of the resident equilibria and the positive abundances and zero growth of the full equilibrium. Comparisons forced by these facts constrain the differences in the determinant identity. Enumerate the possible positive supports of the mixture and the possible transitions on each candidate root cycle. A contradiction at an edge necessary for each cycle excludes that root. Every signed minor is computed from the graph’s independent interaction magnitudes. Undetermined signs must be allowed by the finite check. Without a case split on a shared minor, the comparison test certifies 72 of the original 680 classes. The base comparison replay checks 527 possible root cycles and 27,337 choices of positive support and endpoint across these classes. A control using the attracting cycle $N_1$ supplies five exact rational mixtures, each with zero mean growth on five coordinates and negative mean on the sixth. All five survive the necessary tests. A further test fixes the sign of a mixed determinant throughout each realized root. It checks its negative, zero and positive branches separately, allowing different connections to be ruled out in different branches.

#pagebreak()
= Linear constraints on weighted abundances

Normalize each growth equation by the positive magnitude of its diagonal coefficient. Its zeros and signs and those of the mixtures used in this argument are preserved. Write the resulting off-diagonal magnitudes as $a_(i j)>0$ for present interactions. For a resident equilibrium $y^S$, the contribution of species $j$ to row $i$ now has magnitude $u_(i j S)=a_(i j)y_j^S$. For any two supports $S,T$, the order of $u_(i j S)$ and $u_(i j T)$ is exactly the order of $y_j^S$ and $y_j^T$. This holds simultaneously in all rows that receive input from $j$.

This also gives a test of the proposed cycle itself. Include the full equilibrium and each support on the cycle. Add any further support whose resident abundances must be positive by the principal-minor sign test. Impose every strict invasion and weak exclusion required by the cycle. An inconsistent ordering rules out that cycle for all choices of coefficients. It can then be removed before finding the connected group of supports on which an invariant measure might lie.

Replace these products by real variables and impose these common orderings together with the resident equations, the measured invasion signs on the branch, the full positive equilibrium, and the mean-growth inequalities. For positive mixture weights, the average of each observation lies strictly between its extreme values whenever it varies. Signed sums of the observations have the same property. All retained conditions are linear equalities and inequalities with finite logical alternatives. Every realized mixture satisfies them. If the resulting system is inconsistent, the proposed mixture is impossible.

There are additional identities at a return. For a putative mixture with masses $w_S>0$, introduce variables for $w_S y_j^S$, $w_S u_(i j S)$ and $w_S r_i$. Their sums over the supports are, respectively, the mean abundance, the mean interaction input, and the intrinsic growth rate. The weighted abundance and weighted input still have the same order across supports, since their ratio wherever positive is the common magnitude $a_(i j)$. At each node the weighted growth is the weighted intrinsic rate plus the signed weighted inputs. Its sign equals the sign of the unweighted growth at that node. Sum the weighted equations. At every species present on the proposed connection the sum must be exactly zero.

The computer checks every candidate root cycle and every possibility for which supports have positive mass. To use an edge exclusion it must eliminate all the active sets for that edge. Different edges can use different hypothetical mixtures. Two independent exact real-arithmetic solvers must both report inconsistency on every linear-arithmetic exclusion used for a verdict. The attracting cycle $N_1$ provides a satisfiable control, including a return mixture with five species constrained to zero growth. The two-column lookup tables can overlap across methods. The census counts their union.

#pagebreak()
= Using one interaction strength across communities <ordered-input-method>

Suppose species $j$ contributes to the growth of species $i$ with normalized interaction magnitude $a_(i j)>0$. At two community equilibria with abundances $x_j^S$ and $x_j^T$, the magnitude of the change in this input is
$ d_(i j)^(S T)=abs(a_(i j) x_j^S-a_(i j)x_j^T)
  =a_(i j) abs(x_j^S-x_j^T). $
Every pair of communities shares the same $a_(i j)$. The same identity holds when one of the two points is the barycenter of a proposed occupation measure. A test comparing the order of inputs at individual equilibria uses only part of this constraint.

For strictly positive $u$, introduce a real variable corresponding to $log_2 u$. Use one variable $k_(i j)=log_2 a_(i j)$ throughout. At a nonzero abundance difference, the increment from $log_2 abs(x_j^S-x_j^T)$ to $log_2 d_(i j)^(S T)$ must equal $k_(i j)$. The induced ordering can therefore be compared across different observations. For positive $u,v$, the relations $u<v$ and $2u<v$ have respectively the exact equivalents $log_2 u<log_2 v$ and $1+log_2 u<log_2 v$. Equalities are retained as well. A difference of zero is handled in the original variables. Logarithmic comparisons of differences are imposed only when both quantities are positive.

We add these comparisons to the normalized row equations and the restrictions on positive masses, resident species and mean growth. The solver receives only linear conditions and finite logical alternatives in the enlarged set of real variables. In particular it need not approximate a logarithm. For every actual realization, taking the true logarithms supplies witnesses for all the auxiliary variables. Inconsistency excludes the proposed return mixture. Lean verifies multiplication, strict order, doubling and the comparison of scaled absolute differences over the reals.

*Application.* The eleven-interaction graph with support and negative masks #raw("66a908420:62808000") is qualitatively permanent. Reconstructing all proposed boundary cycles from the graph, joining compatible cycles and checking every nonempty family of positive-mass communities leaves 90 logarithmic exclusions. Z3 and proof-checking cvc5 each establish inconsistency in all 90. The supplement identifies each formula by its root, community masks and digest. The rest of the strata satisfy earlier tests.

#pagebreak()
= Weighting a community by a resident population

Suppose an active family of boundary equilibria carries masses $w_S>0$ summing to one. Let $X$ take the value $x^S$ with probability $w_S$. For every species present in the family choose population units so that $bb(E) X_i=1$. The mean is strictly positive before this change of units. Species absent throughout can use any positive units. Row rescaling retains the sign and zeros of each affine per-capita growth rate $g_h$.

*Proposition.* For an occupied species $i$, the weights $w_S X_i(S)$ are a probability distribution supported exactly on the communities containing $i$. Write $B_(i j)=bb(E)(X_i X_j)$ for its mean in coordinate $j$. Then $g_i(B_(i dot))=0$. For two occupied species the quantity $B_(i j)-1$ is their covariance. For any real vector $v$ on the occupied coordinates,
$ sum_(i,j) v_i B_(i j) v_j >= (sum_i v_i)^2. $

*Proof.* Normalization gives the sum of the new weights. At every community with positive new weight, species $i$ is at equilibrium and its growth is zero. Affineness gives the growth identity at the mean. Symmetry of multiplication gives the same moment for coordinates $i,j$ in either order. Subtracting the square of the mean from the second moment of $sum_i v_i X_i$ gives its variance, which is nonnegative. Each coordinate and each affine growth rate at the new mean is strictly between its extremes on the communities carrying positive new mass whenever it varies there.

The verifier enforces the same interaction orders across these means and the original communities. It tests the variance bounds on vectors with two or three entries equal to $+1$ or $-1$ and all others zero. For the eleven-interaction class with masks #raw("1ca528420:140408400"), the regenerated rooted-cycle enumeration gives four roots. After the previous constraints, four further active strata of the first root, two of the second and one of the third require the new test. Both solvers exclude all seven. The fourth root already passes the earlier tests. This proves qualitative permanence for every allowed realization of this class with a positive equilibrium. On the attracting example $N_1$ the new constraints admit its saturated return, as required.

*One stratum by hand.* Number the species from 0 to 5 in this calculation. The active community masks are 22, 41, 51 and 60, with bit $i$ recording the presence of species $i$. All six abundances vary. Write $mu_i=bb(E) X_i$ in the original units and $C_(i j)=op("Cov")(X_i,X_j)$. Resident complementarity gives $sum_j a_(i j) C_(i j)=-mu_i bb(E) g_i >= 0$. Each diagonal term is strictly negative, so every row needs a strictly positive off-diagonal contribution. Row 0 has only the negative input from 5, hence $C_(0 5)<0$. In succession, rows 5, 2, 3, 4 and 1 then force $C_(2 5)>0$, $C_(2 3)>0$, $C_(3 4)>0$, $C_(1 4)<0$ and $C_(1 5)>0$.

Now $C_(1 5)=bb(E)[X_1(X_5-mu_5)]>0$. Only community 51 contains both 1 and 5, so $x_5^(51)>mu_5$. Comparing the zero growth of resident 5 there with its nonpositive mean growth gives $a_(5 0)(x_0^(51)-mu_0)>=abs(a_(5 5))(x_5^(51)-mu_5)+a_(5 2)mu_2>0$. Thus abundances 0 and 5 are both above their means. These are the only inputs to row 0, both negative. The growth of resident 0 at 51 would be strictly below its nonpositive mean, a contradiction.

#pagebreak()
= Choosing an optimal boundary mixture

Consider the growth columns $G^S$ of the communities actually realized in the recurrent component. If their convex hull meets the nonpositive orthant, minimize $sum_i (G w)_i$ over probability vectors $w$ with $G w<=0$. This feasible set is compact. Finite-dimensional linear-programming duality supplies multipliers $lambda_i>=0$ for the growth inequalities and a scalar $beta$ for the total mass. For $p_i=1+lambda_i$ the optimality conditions are
$ p dot G^T >= beta, quad p dot G^S=beta " whenever " w_S>0, quad lambda_i (G w)_i=0. $
Here $T$ ranges only over actual communities. The inequalities follow by bounding the Lagrangian below on nonnegative weights. At the optimum each term in the sum of the nonnegative slack products must vanish.

Since $p$ is nonzero, the hyperplane $p dot y=beta$ has dimension five. Carathéodory's theorem represents the same optimal mean by at most six of the active columns. This choice preserves all mean-growth equalities. The test compares the common value on the selected communities to the value at every community required by the root cycle. Communities belonging only to a different hypothetical cycle need not obey that comparison.

To use these conditions without an unknown dot product, first choose population units making the interior equilibrium the all-ones vector, and normalize each self-interaction to $-1$. After the optimization, multiply growth row $i$ and its population coordinate by $p_i$. This preserves the negative unit diagonal and all growth signs. In the new units the sum of the six growth rates at each active community is exactly $beta$. In these units the full equilibrium has coordinates $p_i>=1$, equalling one in every coordinate with strictly negative mean growth by complementary slackness. The proof uses these two changes of units only for the equilibrium and invasion equations. The supplement gives the finite restrictions on each root and a two-solver replay. In the eleven-interaction example #raw("762908420:700100420"), two infeasible roots are discarded. Among the 15 remaining roots, 221 candidate mixtures are excluded by resident weighting, 28 by the basic optimizing price, 29 by shared column sums and six by additional principal-coordinate identities. Each of the 286 exclusions, including the two root tests, is independently replayed by both solvers. The supplement gives each exceptional formula and its hash.

For the twelve-interaction graph #raw("6a4870c08:600050c00") one can instead combine optimizing prices with the resident-weighted moments. First choose a saturated optimal mixture. Independently scale the growth rows by its positive prices and the occupied population coordinates by their mixture means. The transformed diagonal coefficients remain negative with unrestricted magnitudes. The supporting hyperplane and moment equations now hold in the same units. Nine grouped formulas cover all 1,655 nonempty choices of active communities across the candidate roots. Both solvers exclude all nine without a restriction on the number of active communities. Lean verifies the dual slack identity, its equality cases, the growth rescaling the six-column bound for means on the optimizing hyperplane, and the column and determinant identities used by the principal-coordinate tests.

#pagebreak()
*An exact sign rule for three variable interactions.* Start with the following eleven-interaction pattern, with recipient species indexing rows, and let the three indicated entries vary independently. Here $a=A_(2 1)$, $b=A_(6 2)$, and $c=A_(5 1)$ each stand for any of the signs $-1,0,+1$. The diagonal signs are fixed and negative.
$ mat(
-,0,0,0,0,+;
a,-,0,0,+,0;
0,0,-,-,0,-;
0,0,+,-,0,-;
c,-,0,0,-,-;
-,b,0,+,+,-
) $
*Theorem.* Among these 27 patterns, the six that guarantee permanence are exactly those satisfying
$ a>=0, quad b>=0, quad a b=0, quad c<=0. $

*Proof.* If $a<0$, the cycle $1 arrow.r 2 arrow.r 5 arrow.r 6 arrow.r 1$ has signs $-,-,+,+$. If $b<0$, the cycle $2 arrow.r 6 arrow.r 5 arrow.r 2$ has signs $-,-,+$. If $c>0$, the cycle $1 arrow.r 5 arrow.r 6 arrow.r 1$ has three positive signs. If both $a$ and $b$ are positive, the cycle $1 arrow.r 2 arrow.r 6 arrow.r 1$ also has three positive signs. Thus the necessary cycle test excludes every sign combination violating one of the four conditions. Losing the guarantee means that some compatible choice of magnitudes and growth rates with a positive equilibrium fails permanence.

For each of the six surviving triples, the supplement matches the signed matrix under relabelling to a separately certified class. The eleven-interaction graph has the proof above. Adding a single positive interaction to row 2 or row 6 gives two twelve-interaction graphs whose boundary communities are excluded by resident weighting, optimal prices and changes of principal coordinates. The other three graphs use an optimal boundary mixture with positive weights on at most six communities. In the grouped moment equations the mean-abundance normalization leaves the negative diagonal magnitudes free. A selected support list rejected by an exact fixed-support price calculation can therefore be excluded as a whole. The choice of optimizing mixture is shared and each calculation uses its own valid change of units. The final grouped refutations and the exclusions they use are independently replayed with two solvers. Lean verifies the cycle test for all 27 sign assignments. The six permanence verdicts use the dynamical arguments and separately replayed arithmetic certificates described above. $square$

For the two optional beneficial interactions the result distinguishes the individual and joint effects. Either can be present on its own. Once both are present they close an all-positive directed cycle, regardless of the sign chosen for the third interaction.


#pagebreak()
= An exposed boundary mixture under reweighting

Suppose a recurrent boundary component admits a mixture of communities whose mean growth is nonpositive in every species. Choose the optimum and its strictly positive price vector $p$ as in the preceding section. Write $G^S$ for the growth at a community $S$ and $beta$ for the optimal price. All positive-mass communities have $p^top G^S=beta$. All realized root communities have price at least $beta$.

The root enumeration, separation and normalization arguments are given in @app-prices, including a worked exclusion.

*Proposition.* Normalize each occupied species $j$ so that its abundance $X_j$ has mean one under the optimizing probability $w$. The price of the growth at each of the following population vectors is exactly $beta$:
$ E_w X, quad E_w (X_j X) quad (E_w X_j=1). $

*Proof.* The first vector is the mean of the populations under $w$. For the second, give community $S$ weight $w_S X_j^S$. These weights are nonnegative, sum to one, and are supported on the original positive-mass communities. Growth is affine in population, so averaging the constant price gives $beta$ under either probability. The $k$th coordinate of the second vector is $E_w(X_j X_k)$. Consequently the normalized chart for every resident uses the same symmetric table of second moments. In the chart with occupied mean abundance one, the magnitude of the diagonal input at the full equilibrium is exactly $p_i$. It is at least one and equals one whenever species $i$ has strictly negative mean growth, by complementarity.

For a fixed set of occupied communities, sum any selected receiving rows in a donor column $j$. Its signed input has the form $c X_j$ at every physical community and at every mean above, for a single real coefficient $c$. Its value at the positive equilibrium determines the sign of $c$. For individual input magnitudes $c>0$, rational comparisons between abundances also hold between inputs after multiplication by $c$. These constraints use the same interaction coefficients at all the means. To prove permanence we enumerate the candidate components, exclude specified sets of occupied communities, then exclude any remaining mixture. The root census, the individual exclusions, and the final grouped queries can each be regenerated from the signed graph.

Lean verifies both price identities, the recovery of the diagonal price, and the comparisons of scaled inputs. Z3 and proof-checking cvc5 verify the finite exclusions. For a long formula the replay may retain a subset of its original assertions. It checks the digest against the regenerated formula and verifies that the retained assertions alone are inconsistent. The dynamical implication continues to use the boundary-component argument in this paper.

Five further classes use the same argument: #raw("1cec28420:a028020"), #raw("346c18c20:240018400"), #raw("662918420:602008020"), #raw("666898220:600090020"), and #raw("6668b0220:600090020"). Their replay has 48 grouped root queries, 59 fixed-support ratio queries, nine chart queries, three midpoint queries, one infeasible-root query and four exact combinatorial exclusions. The 120 arithmetic obligations are checked by both solvers; 58 use hash-bound subsets of the regenerated assertions and 62 use the entire formula. An inconsistent subset refutes the original formula because it adds no hypothesis. Twelve provisional exclusions were discovered using extra constraints on an extreme optimizer. Their final inconsistent subsets omit every one of those constraints, so the delivered proof uses the weaker ordinary priced-mixture formulas throughout. The generic extreme-point argument is unnecessary for these five classification results.

#pagebreak()
= A four-cycle and its attached branch

Consider five reciprocal pairs $1 ↔ 5$, $5 ↔ 6$, $6 ↔ 2$, $6 ↔ 4$, and $4 ↔ 3$, together with a possible interaction from 3 to 2. Each of these eleven directed coefficients may be positive, negative, or zero, independently. The diagonals are strictly negative. With all eleven arrows present the only long directed cycle is $2 arrow.r 6 arrow.r 4 arrow.r 3 arrow.r 2$. The path attached to species 6 is $6 ↔ 5 ↔ 1$.

*Theorem.* A sign assignment on these arrows guarantees permanence exactly when it meets both conditions below.

+ Every surviving two-cycle and the four-cycle, if present, has exactly one inhibitory arrow.
+ The following configuration is absent. The whole four-cycle and both reciprocal pairs on $6 ↔ 5 ↔ 1$ are present. The unique inhibitory arrow of the four-cycle meets species 3, and both inhibitory arrows of the branch point toward species 5 or both point away from it.

*Proof.* Failure of the first condition violates the necessary cycle criterion [1]. In the configuration in the second condition, the four choices of inhibitory arrows are precisely the four signed embeddings of the listed relays of motifs $M_1$ and $M_3$ on this graph. A realization failing permanence persists under the allowed extra interactions by the relay extension result. Conversely, the strong-component census certifies every surviving assignment. The new ingredient is the price proof for the eleven-interaction minimum #raw("6a190a810:a0900010"). The verifier generates every unsigned support and its simple cycles, decomposes it into strong components, and checks every admissible signing against the component certificates. The graph rule gives 45,685 permanent assignments, 32 admissible failures, and 131,430 cycle failures among the $3^11$ labelled assignments.

Allow in addition the arrow $1 arrow.r 6$ to vary freely. This closes the triangle $1 arrow.r 6 arrow.r 5 arrow.r 1$. The seven possible simple cycles are now the five reciprocal pairs, the four-cycle and this triangle. On this expanded graph the complete rule is the cycle test followed by exclusion of eleven placements of the known motifs or their relays. The #source("check_branched_cycle.py")[branched-cycle checker] reconstructs the placements in the displayed labels and compares the rule with the component census for all $3^12$ assignments. It gives 118,243 permanent assignments, 248 admissible failures and 412,950 cycle failures. These counts are for assignments on fixed labelled arrows. The global census counts graphs up to relabelling.

There is a smaller rule when the original eleven signs are fixed at the new minimum. Allow $a=A_(5 4)$ and $b=A_(6 1)$ to vary. Of the nine assignments, precisely the four with $a>=0$ and $b<=0$ guarantee permanence. If $a<0$, the cycle $4 arrow.r 5 arrow.r 6 arrow.r 4$ has two inhibitory arrows. If $b>0$, all three arrows of $1 arrow.r 6 arrow.r 5 arrow.r 1$ are positive. Each of the other four matrices has a separate exposed-mixture certificate. Lean verifies the list of allowable simple cycles on the twelve-arrow graph and the cycle calculation for the nine assignments.

#pagebreak()
= A twelve-arrow rule and two seventeen-arrow extensions

Consider the reciprocal pairs $1↔5$, $2↔4$, $3↔6$, $4↔6$, and $5↔6$, together with $3 arrow.r 5$ and $5 arrow.r 2$. Every arrow may independently have either sign or be absent. Besides the five two-cycles, the only simple cycles are
$ 3 arrow.r 5 arrow.r 6 arrow.r 3, quad
  2 arrow.r 4 arrow.r 6 arrow.r 5 arrow.r 2, quad
  2 arrow.r 4 arrow.r 6 arrow.r 3 arrow.r 5 arrow.r 2. $
*Theorem.* This family is qualitatively permanent exactly when every surviving cycle has one negative arrow and none of the following signed diagrams is present. In each row, required arrows not listed as negative are positive.

#text(size: 9.5pt)[#tbl(columns: (auto, 1fr, 1fr), rule,
  [Diagram], [Required arrows], [Negative arrows], rule,
  [$M_1$], [$2→4,3→5,4→2,4→6,5→6,6→3,6→4$], [$3→5,4→2,4→6$],
  [$M_3$], [$2→4,3→5,4→2,4→6,5→6,6→3,6→4$], [$2→4,3→5,6→4$],
  [$F_1$], [$1→5,2→4,3→6,4→2,4→6,5→1,5→2,6→3,6→5$], [$1→5,2→4,6→3$], rule)]

The proof enumerates the eight cycles and all placements of the known obstructions in the unsigned graph. There are exactly these three placements. Every admissible assignment avoiding them has positive certificates on all its strongly connected components. The last required certificate is the conditional-price test for #raw("7238b0210:6000b0010"). Thus the component theorem completes the rule. Of the 531,441 assignments, 114,943 are permanent, 60 are admissible failures and 416,438 fail the cycle condition.

For a larger family add $1→3$, $2→6$, $3→4$, and $6→1$ to the allowed arrows. Define $H_1$ by additionally permitting $2→3$, and $H_2$ by instead permitting $3→2$. Each seventeen-arrow family has a complete rule: the cycle test followed by avoidance of the known signed obstructions. The relevant types are the four five-species motifs and their single relays, together with $N_1,N_2,T_1,T_2,F_1,C_1,B_1$; $F_2$ cannot embed. The counts in these fixed labels are

#text(size: 9.5pt)[#tbl(columns: (auto, auto, auto, auto, auto), rule,
  [Family], [All assignments], [Permanent], [Admissible failure], [Cycle failure], rule,
  [$H_1$], [129,140,163], [6,711,898], [30,126], [122,398,139],
  [$H_2$], [129,140,163], [8,034,883], [27,550], [121,077,730],
  [$H_1 inter H_2$], [43,046,721], [3,083,020], [12,171], [39,951,530],
  [$H_1 union H_2$], [215,233,605], [11,663,761], [45,505], [203,524,339], rule)]

The intersection has the sixteen shared arrows. Inclusion-exclusion therefore gives the displayed union without double counting. These are assignments on fixed arrows, not newly resolved isomorphism classes. For verification, enumerate every unsigned subgraph, factor it into strongly connected components, and enumerate all admissible internal signings. The remaining intercomponent signs are independent and contribute a power of two. A separate replay compared all 127,323 distinct signed components encountered with the regenerated complete census, checking the canonical labels independently and rejecting every unresolved component. This proves the rules at every deletion density within these two templates.

#pagebreak()
= Independently varying all interactions into one species

The preceding rules quantify over all coefficients of a signed graph. A direct coefficient calculation gives explicit certificates for the 233 signed graphs in the supplementary cone tables. Normalize the six diagonal entries to $-1$ and prescribe the interior equilibrium $bold(1)$. Fix one recipient species $i$. Give every nonzero off-diagonal entry outside row $i$ its specified sign and unit magnitude. In row $i$, retain the indicated signs and allow their magnitudes to vary independently over $[0,infinity)$. Set $r=-A bold(1)$ for each such matrix.

*Theorem.* Every system in these 1,398 coefficient families is permanent. Each family has between one and five independently variable magnitudes. The certificate permits the variable magnitudes in the selected row to reach zero.

*Proof.* Write $M=-A$ and put $v=(1,t_1,dots,t_d)$ for the vector of magnitudes in the chosen row with an initial homogeneous coordinate. For each proper support $S$, the principal determinant $D_S$, the resident Cramer numerators, and the bordered determinants $N_i^S$ giving the outsider growth numerators are affine functions of the parameters. Only one row varies, including its intrinsic growth term. The replay checks that $D_S$ has positive constant term and nonnegative coefficients. Thus the resident numerators cut out the feasible region by linear inequalities. Homogenizing its closure gives a polyhedral cone in the nonnegative orthant. We may discard a face on which some designated resident is identically zero, since its populations have a smaller support.

For each class and recipient the #source("star-coefficient-weights.tsv.gz")[weight table] gives a single vector $q(v)$ of positive affine weights which works on every feasible support. On each cone, enumerate its extreme rays by taking the null directions of independent active hyperplanes. Write $N^S(v)$ for the six growth numerators with zeros on residents. The score $q(v)^top N^S(v)$ is homogeneous quadratic. The #source("check_star_coefficients.py")[integer verifier] checks nonnegative diagonal coefficients on all rays, strictly positive diagonal coefficients on rays with positive initial coordinate, and nonnegative symmetric coefficients on every pair of different rays. Every feasible point with initial coordinate one uses at least one ray with positive initial coordinate. Expanding its score as a conic combination therefore gives a strictly positive result. Division by $D_S>0$ proves positive weighted growth at every feasible boundary mean. The average-growth permanence criterion applies with the same weights on the entire boundary.

For example, in #raw("66a908420:602008020"), vary the magnitudes $a,b,c$ from species 1, 4 and 5 into species 6. The weights $(12+3b+2c,6+2c,6,6+3b,6+2c,6)$ work for all $a,b,c>=0$. Across all six choices of recipient in each of the 233 graphs the calculation examines 88,074 proper supports, retains 46,093 feasible cells and checks 449,973 quadratic coefficients. Lean verifies positivity of the conic expansion from its diagonal and mixed terms. The exact determinants, ray enumeration and signs are replayed outside Lean.

#pagebreak()
= A polynomial test for all mixtures on a component

Let $M=-A$, let $z>0$ be the interior equilibrium and put $D_S=det M_(S S)>0$. At a resident equilibrium on $S$, eliminating its coordinates expresses the invasion vector as $lambda(S)=L_S z/D_S$. The resident rows and columns of $L_S$ vanish. On the missing coordinates it is $D_S$ times the Schur complement of $M_(S S)$. For a probability vector $mu$ on the candidate communities the mean growth is therefore $K z$, with $K=sum_S w_S L_S$ and $w_S=mu_S/D_S$. Only the rows and columns of species missing somewhere in the active family can contribute.

*Criterion.* If all nonempty principal minors on these contributing coordinates are positive, some species has strictly positive mean growth. Indeed this restriction of $K$ is a P-matrix. Applied to the strictly positive restriction of $z$, the P-matrix sign property gives $z_i (K z)_i>0$ for at least one $i$. Checking the minors on every nonempty active subfamily excludes every saturated mixture in the component.

Expand a minor as a polynomial in the positive interaction gains and nonnegative masses. Collect the absolute values of its negative terms into $N$. From the positive terms choose disjoint groups $A_0,B_0$, leaving $R$, so the minor is $A_0+B_0-N+R$. Direct multiplication of integer polynomials tests whether all coefficients of $4A_0 B_0-N^2$ are nonnegative. If so, $N^2<=4 A_0 B_0<=(A_0+B_0)^2$. Whenever a monomial of $R$ survives on the active subfamily, the minor is strictly positive. The search chooses groups by the exponents of their mass monomials. Each chosen term is counted once. Lean verifies the real inequality and the implication from positive principal minors to positive growth.

*Why grouping matters.* In class #raw("14a528c20:a120020") six feasible resident communities can have the strict entry and exit signs prescribed by the cycle $22,30,60,41,43,51,22$. At the rational realization in the supplement, with $z=(5,13,5,21,47,6)$, the coefficient of $w_(22)^2 w_(41)^2 w_(51) w_(60)$ in the full determinant is $-15 878 184 246$. Expanding by all 180 distinct assignments of those support masks to rows gives the same integer. The grouped proof still certifies the entire sign class. The initial eight-class replay reconstructed 32 candidate cycles. It used 1,984 direct coefficient tests and 32 grouped inequalities, and checked strict positivity on all 1,120 nonempty active strata.

#pagebreak()
= Boundary cycles with two missing species

Consider a simple ring of boundary communities with two missing species at each community. At successive nodes a species is lost and a species is gained. The ordered loss-to-gain pairs are the edges of a directed ring of species. A realized node with a nonnegative loss rate in our notation has invasion rates $-l<=0$ and $g>0$ at its two missing coordinates, and zero at all residents. Let $M=-A$ and $C=M^(-1)$. If the corresponding principal block of $C$ is $mat(a,b;c,d)$, the full positive equilibrium has coordinates $x=b g-a l$ and $y=d g-c l$ on this pair. All principal minors of $C$ are positive. Thus $a,d>0$, $a d-b c>0$, and $b>0$ follows from $x>0$.

Write $u=sqrt(a d)$ and $v=sqrt(a d-b c)$. Direct expansion gives
$ a (b^2 g y-l x (u+v)^2)=(b u g-a(u+v) l)^2. $
Consequently $l x (u+v)^2<=b^2 g y$. On multiplication around the ring, the positive equilibrium coordinates cancel. If $product b<product(u+v)$, the product of all gains exceeds the product of all losses. A mixture assigning positive mass to every node must then have a species with positive mean invasion. Otherwise each weighted gain would be bounded by the corresponding weighted loss at the next node, and multiplication would give the opposite product inequality. If a node is omitted, use a gain whose corresponding loss node has zero mass. This argument includes a zero loss.

For the finite check, let $D=det M$, $Q=op("adj")(M)$, and index an edge by the pair $(i,j)$. Jacobi’s complementary-minor identity gives $Q_(i i) Q_(j j)-Q_(i j) Q_(j i)=D det M_S$, where $S$ is the complementary resident support. All terms under the two square roots are positive. It suffices, for example, to check the polynomial inequality
$ (product_((i,j)) Q_(i j))^2 <= product_((i,j)) (Q_(i i) Q_(j j)+D det M_S). $
Each factor on the right is strictly less than the square of the sum of its two positive square roots. A second coefficientwise bound compares just the positive-coefficient excess of the crossing product over the diagonal product. Write $J=product Q_(i j)$, $U=product Q_(i i)$ and $B=product (D det M_S)$ around the ring. If $E$ is the positive-coefficient part of $J-U$, then $J-U<=E$. Nonnegative coefficients of $B-E^2$ give $J<=U+sqrt(B)$. In the expansion of the product of the radical sums, the term choosing the first summand everywhere equals $U$, the term choosing the second everywhere equals $sqrt(B)$, and every mixed term is positive. Since the ring has at least two edges, the required comparison is strict.

Among the original 74 deletion-minimal patterns, the itinerary enumeration finds 40 such rings: 11 triangles, 27 quadrilaterals, and two pentagons. Each passes a repulsion test. This excludes a nonpositive growth mixture whose active supports form one of these rings. A larger boundary component can contain additional resident supports, which must also be tested to infer permanence of the sign pattern.

#pagebreak()
= Using zero mean growth on a return edge

A species present at an endpoint of a recurrent connection must have zero mean growth in a suitable occupation law. Suppose exactly one active community lacks that species. Its growth is zero in all other active communities and all masses are positive, so its growth there must also be zero. The same conclusion holds whenever all its active growth rates are nonpositive. An active vertex with a newly established zero rate can thus be treated algebraically on a larger coordinate plane. The point still has zero abundance at each added coordinate. Its growth vanishes on the enlarged index set, and the corresponding principal matrix is nonsingular, so it is the same equilibrium point. Resident-deletion inequalities requiring positive abundances are applied only on the original supports.

After this step, a loss-to-gain ring can admit an estimate stronger than the individual coefficient comparisons. The positive growth of the entering species and the positive interior equilibrium force the appropriate crossing cofactor to be positive. In the verified cases this inequality restricts one gain to an interval whose endpoints are rational functions of the others. Substitution with a new positive variable clears that inequality. Expanding the product of the square-root bounds from the preceding section then leaves positive radicals and integer monomials. For an edge subset $I$, the corresponding term is $sqrt(L_I R_I)$ with $L_I=product_(e in I) D product_(e in.not I) Q_(i i)$ and $R_I=product_(e in I) det M_(S_e) product_(e in.not I) Q_(j j)$, writing $e=(i,j)$. To cover a term $h g^m$ in the positive-coefficient part of $J-U$, reserve $a g^u$ from $L_I$ and $b g^v$ from $R_I$ with $u+v=2m$ and $h^2<=a b$. Here $g$ is the vector of positive gains. For each $I$, Cauchy–Schwarz bounds the sum of these target terms by the square root of the product of the two reserved sums, at most $sqrt(L_I R_I)$. Each allocation is debited before the next. Covering the positive coefficients and leaving a strictly positive coefficient on the other side gives strict inequality for all positive gains. Lean verifies the finite allocation inequality, the zero-rate arguments and the coordinate-plane identity. The three initial graph certificates cover twelve rooted cycles and 420 positive-mass return strata.

Resident-weighted means give another edge test. Require zero growth on the union of the two endpoint supports, reweight by each resident, and exclude candidate mixtures by the earlier moment equations. A proof covers a cycle when its excluded edges intersect every possible directed ordering of that cycle. The two implementations regenerate their rooted components separately.

#pagebreak()
= Eliminating species from mixtures of communities

The bound also applies when a column is itself an average of communities. Suppose species $i$ is absent from every community in the column, and the column’s only nonzero growth rates are a loss $-l$ at $i$ and a gain $g$ at $j$. Write the column’s mean abundance as $bar(y)$ and the full equilibrium as $z$. The inverse relation now gives $z_i=b g-a l$ exactly, while $d g-c l=z_j-bar(y)_j<=z_j$. Substituting into the square inequality supplies the same upper bound with $z_i,z_j$. This permits elimination of an intermediate species. If it gains in just one feasible column, add the multiple of that column needed to cancel its loss in each other affected column. When the other gain stays positive and the prospective losing species remains absent throughout the combined column, the reduced system can use the ring bound. Branch on the supports with positive mass or prove feasibility before using a column as a pivot.

For example, take the class with masks #raw("7058b0210:200030210") and the candidate supports $27,30,49,53,60$. In this example only, count species from zero as in the verifier. At support 49, species 2 gains and species 1 and 3 can lose. At support 53, species 3 gains and species 1 can lose. Add $-lambda_3(49)/lambda_3(53)$ times the second growth column to the first and divide by the sum of their coefficients to obtain a mean column. Species 1 is absent at both supports. The reduced list gives the loss-to-gain ring $0 -> 1 -> 2 -> 5 -> 0$, which passes the polynomial test.

Across the 74 patterns in the deletion-minimal sample the replay finds 157 candidate orderings in which each community has a single expanding outsider and every other outsider has nonpositive growth. The enumeration uses the entire support list of each candidate cycle record and counts an identical ordering once per pattern. Of these orderings, 141 pass the mixture elimination or ring test. The remaining 16 have inconsistent growth signs once the required resident communities are imposed. This includes every one of the 40 rings above. Components combining several cycles require a test on the full collection of their possible supports.

#align(center, tbl(columns: 4, align: (left, right, right, right),
  table.header([Cycle length], [Candidates], [Mixture test], [Inconsistent signs]),
  rule, [3], [11], [11], [0], [4], [49], [44], [5],
  [5], [65], [58], [7], [6], [32], [28], [4],
  rule, [*Total*], [*157*], [*141*], [*16*], rule))

#pagebreak()
= Verification <verification-methods>
#set text(size: 11.5pt)
#set par(leading: 0.62em, spacing: 0.8em)

*The theorem.* Import #formal("Hybrid/FinalAssembly")[`Maths.SixSpeciesClassification.Hybrid.FinalAssembly`] at #formal("Hybrid/FinalAssembly")[proof revision #raw(revision.slice(0, 12))]. In the namespace `Maths.SixSpeciesClassification.Hybrid.Coverage`, the theorem `FinalAssembly.classification` proves the #formal("Classification")[equivalence] for every real six-by-six interaction matrix with strictly negative diagonal. It includes positive global existence and bounds common to all solutions from positive starts for each realization admitting a positive equilibrium. The theorem `FinalAssembly.edge_deletion` allows arbitrary changes in surviving magnitudes, with the equilibrium premise applied anew. Both diagonals must stay negative.

*Necessity.* #formal("HKS/Necessity")[`HKS.cycle_necessity`] gives the cycle condition. This supplies the admissibility hypothesis of #formal("CatalogueHostFailure")[`obstruction_host_failure`], which treats every signed embedding of any of the 49 rows into a six-species host, even with additional arrows. Lean reads the same #source("minimal-obstructions.tsv")[catalogue] as the article.

*Sufficiency.* If a nonempty proper subset receives no outside input, #formal("Hybrid/Reducible")[component reduction] applies. Its five-species case uses 38 of the 551 signed templates below. Otherwise the graph is strongly connected. Positive arrows form an acyclic graph. Every negative arrow closes a simple cycle, whose other arrows must all be positive. Thus in a topological order of the positive arrows every negative arrow points backward. The 30 presence bits now determine all signs, including zeros.

An interval of supports specifies required and forbidden bits and leaves the others free. Lean checks a refutation of the assertion that a support misses all #formal("Hybrid/CoverageAll")[8,481 intervals]. Of these, 946 exhibit an incoming cut, a forbidden cycle or an obstruction. The others give 1,819 placements of 551 templates and 5,716 placements of 2,230 exact patterns. Intervals may overlap. The #formal("Hybrid/Optional")[template proofs] treat the permitted deletions directly. Applying #formal("Hybrid/ProgressSlim")[`ProgressSlim.classification_of_templates`] to #formal("Hybrid/FinalTemplates")[`FinalTemplates.proved`] completes the equivalence. The general deletion theorem and `criterion_suffices` follow from it. A #link(base + "verification/CheckCover.lean")[second derivation] combines the two kinds of certificates without importing the final module or its immediate reduction.

*Replay.* Before packaging, a clean build and kernel replay covered all 2,890 modules of the proof, including its transitive project imports. It used Lean 4.34.1 and cached libraries of the pinned dependencies. The six final declarations reported only `propext`, `Classical.choice` and `Quot.sound`. A separate audit checked 537,349 project declarations in the classification environment. See the #link(base + "verification/README.md")[replay guide] for input checks, resource requirements and the separate audit commands.

From the repository root, run the #link(base + "verification/install_inputs.py")[input installer] and #link(base + "verification/replay.py")[replay script] as follows. Supply the directory of 15 input archives, full proof commit ID, Lean binary directory, compiled Lake packages and a fresh output directory outside the checkout. For each module the runner compiles its source and invokes `leanchecker -v` on the resulting module. Use the full revision below for `COMMIT`.
#align(center, raw(revision))

```sh
python -B verification/install_inputs.py --archives ARCHIVES
python -B verification/replay.py build --project . --revision COMMIT \
  --toolchain-bin BIN --packages PACKAGES --out OUTPUT
```

#pagebreak()
*The decision and the counts.* #formal("GraphDecision")[`GraphDecision.accepts_iff`] identifies Lean’s integer sign test with the graph criterion on a real matrix of those signs. #formal("CatalogueCycles")[`CatalogueCycles.minimal_graph_failure`] proves graph minimality under strict vertex or edge deletion. At six vertices the equivalence converts this directly into ecological minimality. To compare a smaller graph, pad it to six vertices with isolated species. No cycle uses an isolated vertex and each listed obstruction requires an incoming arrow at every vertex. The graph test therefore gives the same answer. Each isolated coordinate with a positive equilibrium obeys an independent logistic equation and tends to its equilibrium. One may extend solutions by these coordinates, or fix them at their equilibria and restrict, so padding also preserves qualitative permanence in both directions.

The formal proof needs no numerical census. An independent #note("census.md")[recount] canonically orders the strong components, counts fixed sign assignments under permutations and assembles reducible graphs by inclusion-exclusion on source components. Of the #status(pos) qualifying classes, 991,618 are strongly connected and 71,429,085 are reducible. These are counts up to simultaneous permutation. Lean’s placements describe intervals of ordered supports. The external programs and solver traces require separate checks.

*A single trajectory witnessing failure.* This is a written consequence of the host constructions, stronger than the sign-class verdict alone. Fix a listed embedding in an admissible six-species host. Use the construction for that row to choose coefficients and rates admitting a positive equilibrium. Where the proof by contradiction takes a global solution from hypothetical permanence, use #formal("AdmissibleFlow")[`admissible_global_bounds`] instead. It supplies a global positive solution from the prescribed start and a common eventual upper bound.

For the four motifs, 37 relays, $N_1,N_2,F_1,F_2,C_1$ and $B_1$, the construction provides the hypotheses of the #formal("ContractingWindows")[return estimate]. We have a region containing this start, a time $T>0$, nonnegative integer weights $w_i$ and $c<0$. Each positive start in that region returns there after $T$ with integrated weighted growth at most $c$. The strict inequality forces $W=sum_i w_i>0$. Integrating the logarithmic equations gives
$ (min_i x_(i) (n T))^W <= P(n T) <= P(0) exp(n c), quad P(t)=product_i x_(i) (t)^(w_i). $
On the late orbit the upper bound and affine growth give $g_(i) (x(t))<=K$ for all $i$ and some $K>=0$. Following a minimizing coordinate over the next interval gives $min_i x_(i) (n T+s)<=exp(K T) min_i x_(i) (n T)$ for $0<=s<=T$. Hence the minimum tends to zero in continuous time.

For $T_1,T_2$ the #formal("Hosts/SchurHostDynamics")[perturbed barrier estimates] keep the prescribed orbit in the invariant region with slow mass $S<=2$. For $H=frac(u_0 u_1 u_2,S^3)$ they give $log H(t)<=log H(0)-t/1600$. The cube of the smallest slow abundance is at most $8 H(0) exp(-t/1600)$, which tends to zero. Relabelling preserves the minimum. The minimizing species may change. The open basin in @relay-witness is a separate result for that example.

#pagebreak()
#set text(size: 11.1pt)
#set par(leading: 0.5em, spacing: 0.65em)
*Selected methods.* The following results and the scope notes in the individual chapters describe particular arguments. The universal theorem establishes the verdict even where a chapter gives a written proof of a step or uses a different certificate. In particular, the #formal("Hosts/CycleHostTheorems")[$N_1,N_2$] and #formal("Hosts/B1Hosts")[$B_1$] host theorems establish failure without requiring a formalization of each attraction or Morse decomposition argument below.

For the explicit counterexample in @relay-witness, the Lean theorem #raw("six_species_counterexample") constructs the flow and the four connections and proves attraction on the boundary and in the full orthant. Lean constructs global positive solutions for triangular systems in any species order and proves convergence to a positive equilibrium when one exists. It verifies relabelling, the relay equilibrium and invasion identities, and the finite blocking checks over all $7^6$ four-species pair assignments. The kernel checks the candidate integer bitmaps against their definitions.

For $N_1,N_2$ Lean checks all 128 coordinate planes, the positive equilibria, the ten resident Hurwitz tests, the target and full-face sign conditions for diagonal Lyapunov stability, all four required invasion-graph orderings, and every strict characteristic inequality. Kernel replay and the transitive axiom audit cover these results. The connection and attraction implications for these five-saddle cycles use the cited analytic theorems. For $T_1,T_2$, Lean constructs global positive trajectories and proves failure of qualitative permanence end to end. It also proves the downstream scalar estimate in arbitrary finite dimension, the passage from fixed-time growth of abundance ratios to the continuous lower bound, and the exact F2 matrix and attraction inequalities. Lean also proves uniqueness of saturated equilibria for matrices with positive principal minors, the implication from positive principal minors to positive growth, and the terminal-component data for B1. Lean proves the monomial evolution on every face and extends strict boundary contraction to a trapping strip with decay at all real times. For B1, Lean derives the zero mean growth of each positive resident from its population equation, evaluates affine growth at the mean densities, and derives a common contraction time from the bounds on disjoint resident pieces approached by every outside orbit using recurrence and invariant probabilities. The ecological Morse decomposition for B1 is presented here as a written argument.

For the signed-path criterion Lean checks the real-matrix identities and the paths of the seventeen-interaction example. For the hyperplane theorem Lean checks skew cancellation, equilibrium location, the positive flux bound, the scalar relative-difference estimate, integrability and decay of the absolute gap, and even cardinality of the support for a nonsingular matrix. Lean also proves convergence under the scalar Lyapunov inequality with integrable forcing. The quotient Morse and growth arguments use the written proofs. The all-face cofactor checks are exact integer computations. The passage from invariant measures to permanence uses the analytic argument above. Lean constructs an invariant probability from diverging return segments, proves its return-coordinate growth equalities, and verifies the signed separation inequality. Lean also proves the finite covariance identity, the necessary positive incoming contribution, the oriented maximal-minor relation for abundance and growth differences, and the ring product inequality. The compactness and facet Morse arguments reducing uniform permanence to these tests are proved in @boundary-appendix. The individual sign tables and polynomial expansions use exact, separately replayable computer certificates. Two solvers replay the ordered-input and weighted-return exclusions. Lean proves the affine mean identity, strict straddling, the weighted growth-row identity and preservation of input order under a shared positive interaction. Lean also checks the logarithmic scale comparisons and the finite identities for resident-weighted means and second moments. The general invasion-graph and fast-species theorems have written proofs. Z3 and cvc5 check real-arithmetic exclusions, and separate programs check the six-species counts.

#pagebreak()
*Family proofs.* #formal("Hybrid/Combined680")[`Hybrid.Combined680.classes`] proves that the 680 return-test keys represent distinct sign classes up to relabelling and establishes permanence for each. The #note("lean-coverage.tsv")[index] also identifies 36 of these keys covered by four family proofs recorded at #raw("bc45ebaa841f"). The other 644 have no separately indexed family theorem.

For all eight Profile A sign patterns, #raw("ProfileAFamily.qualitatively_permanent") proves qualitative permanence under the positive-equilibrium premise for the original interaction matrix. For the base pattern, #raw("profile_a_end_to_end") also gives existence and forward uniqueness for every positive initial state. For the seven nonempty choices, Lean constructs the resident sets and places each relevant saturated boundary measure in a recorded root. The kernel checks the 57 records, coverage by 11 families, and the 21 finite refutations required for the original equations. The #source("continuation/profile-a-uvw-localization-2026-11-29/README.md")[earlier Profile A audit] checked 54,470 declarations and admitted only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound").

For the eight averaged classes of @app-bulk-optional, each of the three optional interactions may vanish or be strictly positive. Lean proves qualitative permanence in the original equations for every realization admitting a strictly positive equilibrium. Subtracting two formal face equations cancels the intrinsic growth term. The resulting row compares growth differences with signed population differences, using the same optional coefficient on every pair of faces. Lean verifies the comparison clauses and the facet, subface and placement refutations. Recurrence and saturation then restrict the occupied supports to the 77 ordinary selections. The weighted growth inequality of @app-bulk-optional excludes saturation in every selection. The theorem supplies a unique positive global forward solution from each positive initial state and verifies the permutations to all eight census keys. The zero-input class also has an independent proof using 77 ordinary and three exceptional selections.

For the distinct family, the four optional positive interactions give sixteen census keys. A single facet refutation proves acyclicity within every proper facet. Induction on support size constructs the proper resident attractors. Every boundary chain on a physical outer face lies in one smaller core, and that core admits an invader from the outer face. A second refutation places any candidate saturated full-system boundary measure into one of 54 selections. Three satisfy the original cycle inequality. For the remaining 51, combining growth rows 0 and 5 eliminates population 0 and allows the actual weights of faces 26 and 27 to be added. The resulting inequalities exclude saturation and give qualitative permanence for all sixteen patterns, with existence and forward uniqueness for each positive initial state.

For the four sign patterns with optional losses from species 4 and 5 into species 0 (zero-based labels), the base census key is #raw("5a84a1810:480421000"). Lean proves that every candidate saturated boundary measure satisfies one of nine selections of occupied faces and their growth inequalities. Each linear combination of populations uses the same positive face masses. If one occupied value exceeds its weighted mean, another falls below it. Applied to the face equations, these comparisons contradict saturation in all nine selections. The resulting permanence theorem covers all four census keys in the original equations, with existence and forward uniqueness from each positive initial state.

For these historical checks, after #raw("lake build") at #raw("bc45ebaa841f"), replay the Profile A atlas and the family permanence theorems from the repository root.

```sh
lake env leanchecker -v Maths.SixSpeciesClassification.ProfileAUVWAtlas
lake env leanchecker -v Maths.SixSpeciesClassification.ProfileAUVWPermanence
lake env leanchecker -v Maths.SixSpeciesClassification.AveragedFamilyPermanence
lake env leanchecker -v Maths.SixSpeciesClassification.DistinctPermanence
lake env leanchecker -v Maths.SixSpeciesClassification.OrderedLossPermanence
```

The #note("README.md")[classification guide] links each family theorem to its input clauses, their mathematical interpretations and the refutations checked by Lean.

#pagebreak()
#set text(size: 11.3pt)
#set par(leading: 0.58em, spacing: 0.72em)
#include "../proofs/relay-witness.typ"

#pagebreak()
#include "../proofs/boundary-measures.typ"

#pagebreak()
#include "../proofs/component-transfer.typ"

#pagebreak()
#include "../proofs/saddle-certificates.typ"

#pagebreak()
#include "../proofs/quantitative-traps.typ"

#pagebreak()
#include "../proofs/optimal-prices.typ"

#pagebreak()
#include "../proofs/eleven-mixtures.typ"

#pagebreak()
#include "../proofs/five-supports.typ"

#pagebreak()
#include "../proofs/twelve-extensions.typ"

#pagebreak()
#include "../proofs/three-five-extensions.typ"

#pagebreak()
#include "../proofs/positive-input-four.typ"

#pagebreak()
#include "../proofs/positive-input-five.typ"

#pagebreak()
#include "../proofs/row-five-comparisons.typ"

#pagebreak()
#include "../proofs/nested-populations.typ"

#pagebreak()
#include "../proofs/row-five-compensation.typ"

#pagebreak()
#include "../proofs/correlated-rectangles.typ"

#pagebreak()
#include "../proofs/distinct-five.typ"

#pagebreak()
#include "../proofs/physical-rectangles.typ"

#pagebreak()
#include "../proofs/coupled-sources.typ"

#pagebreak()
#include "../proofs/joint-mn-rectangles.typ"

#pagebreak()
#include "../proofs/two-gap-cone.typ"

#pagebreak()
#include "../proofs/coupled-input-extensions.typ"

#pagebreak()
#include "../proofs/row-one-inputs.typ"

#pagebreak()
#include "../proofs/two-gap-feedback.typ"

#pagebreak()
#include "../proofs/profile-b.typ"

#pagebreak()
#include "../proofs/profile-4e.typ"

#pagebreak()
#include "../proofs/two-gap-terminal.typ"

#pagebreak()
#include "../proofs/averaged-extension.typ"

#pagebreak()
#include "../proofs/source-terminal.typ"

#pagebreak()
#include "../proofs/profile-a.typ"

#pagebreak()
#include "../proofs/profile-562.typ"

#pagebreak()
#set text(size: 11pt)
#set par(leading: 0.55em, spacing: 0.65em)
#include "../proofs/terminal60.typ"

#pagebreak()
#include "../proofs/post-profile-a.typ"

#pagebreak()
#include "../proofs/profile-a-family.typ"

#pagebreak()
#include "../proofs/profile-a-w.typ"

#pagebreak()
#include "../proofs/profile-a-uvw.typ"
#include "../proofs/bulk-optional.typ"
#include "../proofs/bulk-four-input.typ"

#pagebreak()
#heading(numbering: none)[References]

#text(size: 11pt)[
#set par(leading: 0.55em, spacing: 0.65em)
1. J. Hofbauer, R. Kon and Y. Saito. _Qualitative permanence of Lotka–Volterra equations._ J. Math. Biol. 57 (2008), 863–881. #link("https://doi.org/10.1007/s00285-008-0192-0")[Publisher].

2. M.-M. Beldiman and A.-D. Halanay. _A five-species counterexample to the Hofbauer–Kon–Saito conjecture on qualitative permanence._ #link("https://arxiv.org/abs/2610.38374v3")[arXiv:2610.38374v3].

3. T. J. Picou. _A six-species counterexample to four-motif containment for qualitative permanence._ #link("https://github.com/tpicou/Lotka-Volterra/tree/297a6c2b36e382d6e0e44e46aa949a0741360846/research/counterexample")[Paper and Lean sources].

4. N. Fenichel. _Geometric singular perturbation theory for ordinary differential equations._ J. Differential Equations 31 (1979), 53–98. #link("https://doi.org/10.1016/0022-0396(79)90152-9")[Publisher].

5. J. Hofbauer. _Heteroclinic cycles in ecological differential equations._ Tatra Mt. Math. Publ. 4 (1994), 105–116. #link("https://homepage.univie.ac.at/josef.hofbauer/94tatra1.pdf")[Paper].

6. J. Hofbauer and S. J. Schreiber. _Permanence via invasion graphs: incorporating community assembly into modern coexistence theory._ J. Math. Biol. 85 (2022), 54. #link("https://doi.org/10.1007/s00285-022-01815-2")[Publisher].

7. S. Patel and S. J. Schreiber. _Robust permanence for ecological equations with internal and external feedbacks._ J. Math. Biol. 77 (2018), 79–105. #link("https://doi.org/10.1007/s00285-017-1187-5")[Publisher].

8. P. Magal and X.-Q. Zhao. _Global attractors and steady states for uniformly persistent dynamical systems._ SIAM J. Math. Anal. 37(1) (2005), 251–275. #link("https://doi.org/10.1137/S0036141003439173")[Publisher].

9. R. M. May and W. J. Leonard. _Nonlinear aspects of competition between three species._ SIAM J. Appl. Math. 29 (1975), 243–253. #link("https://doi.org/10.1137/0129022")[Publisher].

10. I. Stewart, M. Golubitsky and M. Pivato. _Symmetry groupoids and patterns of synchrony in coupled cell networks._ SIAM J. Appl. Dyn. Syst. 2 (2003), 609–646. #link("https://doi.org/10.1137/S1111111103419896")[Publisher].

11. T. H. Chu. _A class of polynomially solvable linear complementarity problems._ Math. Program. 107 (2006), 461–470. #link("https://doi.org/10.1007/s10107-005-0671-7")[Publisher].
12. P. H. van der Kamp. _Hypergraphs and Lotka–Volterra systems with linear Darboux polynomials._ Journal of Dynamics and Differential Equations 38 (2026), 1331–1352. #link("https://doi.org/10.1007/s10884-025-10446-2")[Article].
13. M. Plank. _On the dynamics of Lotka–Volterra equations having an invariant hyperplane._ SIAM J. Appl. Math. 59 (1999), 1540–1551. #link("https://doi.org/10.1137/S0036139997319463")[Article].
14. A. Figueiredo and T. M. Rocha Filho. _Basins of attraction of invariant regular manifolds._ Chaos Solitons Fractals 40 (2009), 1877–1889. #link("https://doi.org/10.1016/j.chaos.2007.09.070")[Article].
15. D. Rojas La Luz, P. Y. Yu and G. Craciun. _Generalized Lotka–Volterra systems and complex balanced polyexponential systems._ SIAM J. Appl. Math. 86(1) (2026), 371–388. #link("https://doi.org/10.1137/24M1719888")[Article].
16. R. Kon and J. Hofbauer. _Structure of n-dimensional Lotka–Volterra systems for qualitative permanence._ RIMS Kôkyûroku 1309 (2003), 146–153. #link("https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1309-19.pdf")[Article].
17. M. W. Hirsch, H. L. Smith and X.-Q. Zhao. _Chain transitivity, attractivity, and strong repellors for semidynamical systems._ J. Dyn. Differ. Equ. 13 (2001), 107–131. #link("https://doi.org/10.1023/A:1009044515567")[Article].
18. R. Moeckel. _Morse decompositions and connection matrices._ Ergodic Theory Dynam. Systems 8, special issue (1988), 227–249. #link("https://doi.org/10.1017/S0143385700009445")[Article].
19. M. C. Bortolan, P. Kalita, J. A. Langa and R. O. Moura. _A theoretical and computational study of heteroclinic cycles in Lotka–Volterra systems._ J. Math. Biol. 90 (2025), 28. #link("https://doi.org/10.1007/s00285-025-02190-4")[Article].
20. F. Solimano and E. Beretta. _Graph theoretical criteria for stability and boundedness of predator–prey systems._ Bull. Math. Biol. 44 (1982), 579–585. #link("https://im0.p.lodz.pl/~jbanasiak/Mag11/solimano.pdf")[Article].
21. M. Arcak and E. D. Sontag. _Diagonal stability of a class of cyclic systems and its connection with the secant criterion._ Automatica 42 (2006), 1531–1537. #link("https://doi.org/10.1016/j.automatica.2006.04.009")[Article].
22. M. C. Bortolan, P. Kalita, J. A. Langa and R. O. Moura. _Preventing cycles in Lotka–Volterra systems._ arXiv:2611.26473v1 (19 November 2026). #link("https://arxiv.org/abs/2611.26473v1")[Preprint].
]
