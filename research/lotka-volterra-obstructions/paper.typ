// Build from this directory with: typst compile paper.typ
#let title = [No bounded forbidden-subgraph test for\
Lotka–Volterra permanence]
#set document(title: "No bounded forbidden-subgraph test for Lotka–Volterra permanence",
  author: ("Theodore J Picou",),
  date: datetime(year: 2026, month: 12, day: 20, hour: 12, minute: 0, second: 0))
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.78in, bottom: 0.83in),
  numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.61em, spacing: 0.80em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#show heading: set block(above: 0.95em, below: 0.55em)
#show math.equation.where(block: true): set block(above: 0.55em, below: 0.55em)
#show link: set text(fill: rgb("#234e63"))
#let result(label, body) = block(inset: (left: 11pt, y: 2pt), stroke: (left: 1.25pt + rgb("#426374")), [
  *#label* #body
])
#let bib(i, body) = block(inset: (left: 1.7em), above: 7pt,
  [#h(-1.7em)#box(width: 1.7em)[#i.]#body])
#let repo = "https://github.com/tpicou/Lotka-Volterra/"
#let revision = "e96d54a685e62f3bbcd4cf03a542768bf6458aaa"
#let files = repo + "blob/" + revision + "/"
#let proofs = files + "Maths/LotkaVolterraObstructions/"
#let edition = files + "research/"
#let relays = edition + "six-species-classification/RELAYS.md"
#align(center)[
  #text(size: 21pt, weight: "semibold")[#title]\
  #v(4pt)
  Theodore J Picou\
  #v(1pt)
  #text(size: 10.5pt)[December 2026]
]
#v(4pt)
*Abstract.* For every $k$ we construct a strongly connected Lotka–Volterra sign pattern that satisfies the necessary cycle condition for qualitative permanence and fails permanence for an explicit integer realization. Every signed subgraph on at most $k$ vertices is qualitatively permanent. Thus no list of bounded-order forbidden signed subgraphs characterizes the property, even among strongly connected inputs. The construction subdivides one interaction with unit-speed relays. At every length a four-orbit boundary cycle attracts an open set of positive trajectories. Any subgraph small enough to miss the feedback loop instead admits a diagonal Lyapunov function for every compatible interaction matrix.

= The obstruction theorem

Consider $dot(x)_i = x_i (r_i + sum_j a_(i j) x_j)$ with $a_(i i)<0$. The signed graph has an arrow $j -> i$ of sign $op("sgn")(a_(i j))$ for each nonzero off-diagonal entry. A pattern is _qualitatively permanent_ if, for every matrix with those signs and every growth vector admitting a positive equilibrium, all strictly positive solutions exist globally and eventually stay in a common compact subset of the open orthant. The set may depend on the matrix and growth vector, and the entry time on the initial state. Call a pattern _admissible_ if each simple directed cycle of length at least two has exactly one negative arrow. An ordinary signed embedding is an injection preserving each specified arrow and its sign. Vertices and arrows may be omitted when taking a subgraph.

#result([Theorem 1 (unbounded obstructions).], [On strongly connected admissible patterns, no family of forbidden signed subgraphs of bounded order characterizes qualitative permanence. More precisely, for every integer $k>=1$ there is a strongly connected admissible pattern on $max(5,k+3)$ vertices with two properties. An integer realization has a positive equilibrium and an asymptotically stable four-orbit boundary cycle attracting a nonempty open set of positive initial states. For every signed subgraph on at most $k$ vertices and every realization of that subgraph with a positive equilibrium $a$, every positive solution converges to $a$.])

The six-species classification gives 49 minimal forbidden patterns after the admissibility test [4]. For example, take the seven-species graph with two relays. Each of its seven one-vertex deletions passes the #link(files + "research/lotka-volterra-obstructions/verify.py")[six-species test]. Each is therefore qualitatively permanent. The proof for arbitrary cutoffs is independent of this example. Admissibility matters because long all-positive directed cycles already violate the necessary sign condition of Hofbauer, Kon and Saito [1, Thm. 2.3]. Our witnesses pass it at every length.

The proof has two parts. The intact feedback loop sustains an attracting boundary cycle. Cutting the loop leaves a forest. If a positive equilibrium exists, all positive solutions converge to it. To handle a test that is valid only on strongly connected inputs, we show how to complete every small embedded pattern to a permanent strongly connected graph.

#pagebreak()
= Extending the five-species loop

Beldiman and Halanay [2, Thm. 1.2, Cor. 1.3] constructed a five-species attracting cycle and extended it by adding independent species. They asked whether every larger admissible failure contains one of four five-species motifs and suggested longer loops [2, §6]. Subdividing one positive arrow avoids all four [3]. The #link(relays)[fast-species lemma] [4] gives conditions under which a fast relay preserves attraction. Fathi [6, Thm. 6.2] uses two fast mediators for a different problem in competitive systems. Here every relay has the same unit-speed equation.

Take an integer $m>=0$, with core populations $x_1, dots, x_5$ and relays $z_1, dots, z_m$. Write $u=(x,z)$ for the full state and put $z_0=12x_2$. The per-capita rates $f_i$ of the core and $g_j$ of the relays are
$ f_1 &= 1-x_1+x_2+2x_3, & f_2 &= 3-2x_1-2x_2+12x_4, \
  f_3 &= 3-x_1-x_3, & f_4 &= 1-x_4-24x_5, \
  f_5 &= -(m+2)+z_m-x_5, & g_j &= 1+z_(j-1)-z_j. $
Thus $dot(x)_i=x_i f_i$ and $dot(z)_j=z_j g_j$. The long directed loop runs from 2 through the relays to 5, then to 4 and back to 2. It has $m+3$ vertices and its only negative arrow is $5 -> 4$. The other simple cycles are the opposite-sign pairs $1 ↔ 2$ and $1 ↔ 3$. These cycles meet at single vertices, and the whole graph is strongly connected.

At an equilibrium where every relay is present, $g_j=0$ recursively gives $z_j=j+12x_2$. Substitution recovers the five core rates of [2, Thm. 1.2]. The strictly positive core equilibrium is $frac(1,10376) (24797,1759,6331,1832,356)$. The same substitution lifts the four boundary equilibria in the table and leaves their absent-species rates unchanged. The final column gives the per-capita growth rate of every absent species. The unique positive rate in each row selects the next invader.

#align(center)[
  #set text(size: 11pt)
  #set par(leading: 0.66em)
  #table(columns: (12%, 40%, 48%), align: (center + horizon, left + horizon, left + horizon), inset: (x: 6pt, y: 6pt), stroke: none,
    table.hline(stroke: 0.6pt),
    [*Node*], [*Core populations*], [*Absent-species rates*], table.hline(stroke: 0.35pt),
    $A$, $(7/3,0,2/3,0,0)$, $f_4=1, quad f_2=-5/3, quad f_5=-2$,
    $B$, $(7/3,0,2/3,1,0)$, $f_2=31/3, quad f_5=-2$,
    $C$, $(17/4,13/4,0,1,0)$, $f_5=37, quad f_3=-5/4$,
    $E$, $(5/4,1/4,0,0,1)$, $f_3=7/4, quad f_4=-23$,
    table.hline(stroke: 0.6pt))
]
Each resident block misses the long loop and is diagonally stable by §4. Its linearization at the node is Hurwitz. The Jacobian is block triangular, with the absent rates as its other eigenvalues. Its sole expanding eigenvector, up to scaling, has nonzero invader coordinate. The orthant has a global forward flow $Phi_t$. Logistic comparisons bound $x_3,x_4$, then $x_2$, the successive relays, $x_5$ and finally $x_1$. The population factors preserve support at finite times.

Along an arbitrary trajectory the relay rates telescope. On three connecting faces the loss of a core species already cuts the long loop. On the fourth, the relay populations remain dynamical variables. The following cancellation makes it possible to control that face for arbitrary $m$.
#math.equation(block: true, numbering: "(1)", $ f_5 + sum_(j=1)^m g_j = -2+12x_2-x_5. $) <sumrates>

#pagebreak()
= Why four orbits attract positive trajectories

Write $Gamma_m$ for the four nodes and the connecting orbits $A -> B -> C -> E -> A$. We first construct the connections, then show why positive trajectories approach their union. All relays are present in the relative interior of each connecting face.

At each node, restrict the vector field to the face spanned by its resident species and its invader. As in [2, Lem. 3.1], the unstable eigenvector has a nonzero invader coordinate, so the positive branch enters the relative interior of this face. For $A -> B$, $B -> C$ and $E -> A$, the union face also breaks the long loop. The diagonal entropy of §4 gives convergence to the target there. A species present on that face but absent at the target contributes a linear entropy term $d_i x_i$, with nonpositive invasion rate at the target.

In the relative interior of the remaining face $x_3=0$, put
$ H = (x_1^144 x_4)/(x_2^72 x_5^24 product_(j=1)^m z_j^24). $
Differentiating and applying @sumrates gives
$ (dif)/(dif t) log H =144 f_1-72 f_2+f_4-24(f_5+sum_j g_j) = -23-865x_4. $
Here $f_1>=1-x_1$ also bounds $x_1$ away from zero. Solving for $x_4$ in the formula for $H$ gives $x_4(t)<=K exp(-23t)$. On the remaining resident coordinates $y$, the only input from species 4 is $12x_4$ in row 2. For their equilibrium $a$ at $E$, the diagonal entropy satisfies $dot(V)<=-c norm(y-a)^2+K' x_4$. Integration and uniform continuity of $norm(y-a)^2$ on the bounded trajectory imply $y->a$. This supplies the connection $C -> E$.

Each absent rate in the table is nonzero. After removing the zero columns for species 1 and the relays, every row and column has exactly one positive entry. The cycle is therefore simple, hyperbolic and internally stable in the sense of [2, §2]. Proposition 2.3 there gives asymptotic stability within the boundary. Indeed, on a facet missing an invader, its node is locally attracting. Near the other nodes, exits follow the outgoing branch. The remaining facets miss the compact cycle.

To pass to the full orthant, take $P=x_4^200 x_2^17 x_5^88 x_3^2620$. The identity $dot(P)=P Q$ holds throughout the orthant, with $Q=200 f_4+17 f_2+88 f_5+2620 f_3$. Its values at $A,B,C,E$ are $-13/3,-1/3,-19,-15$. Thus $Q$ is strictly negative on both tails of each connecting orbit. The time spent on the middle segment is bounded. Integrating over a sufficiently long common time $T$ and using continuity therefore gives $P(Phi_T u)<=rho P(u)$ near $Gamma_m$, with $0<rho<1$ for this $m$. Let $M$ be the characteristic matrix of absent-species rates restricted to columns $4,2,5,3$. For $q=(200,17,88,2620)^top$, the entries of $M q$ are exactly the four displayed values of $Q$. Thus $p=-q<0$ and $M p>0$, as required by [5, Thm. 1(b)]. With boundary attraction this proves Lyapunov stability and attraction of a neighborhood in the closed orthant. The Lean proof transfers attraction on $P=0$ to small positive levels using this contraction, then passes from sampled to continuous time. A nonempty open set of strictly positive states in this neighborhood satisfies $op("dist")(Phi_t u,Gamma_m)->0$.

#pagebreak()
#set par(leading: 0.64em, spacing: 0.82em)
= Why bounded signed subgraphs miss the failure

Fix $k$ and take $m=max(0,k-2)$, giving $m+5=max(5,k+3)$ species. Every point of $Gamma_m$ has a zero coordinate. Thus for every nonnegative $u$,
$ 0 <= min_i u_i <= op("dist")_(infinity)(u,Gamma_m). $
On the positive open set of §3, the least population tends to zero. This contradicts permanence of the displayed realization, which has a positive equilibrium. Since $k<m+3$, an embedding of at most $k$ vertices must miss a vertex of the long loop.

*Broken-loop lemma.* For any subgraph missing a vertex of the long loop and any compatible matrix $B$, some positive diagonal $D$ makes $D B+B^top D$ negative definite. The underlying undirected graph is a forest. Within a strongly connected component each tree edge occurs in both directions with opposite signs. Starting at a root, choose positive weights recursively so that $d_i b_(i j)+d_j b_(j i)=0$ on each such pair. Within the component the symmetrization is diagonal and strictly negative. Order the components from sources to sinks. When appending a new diagonal block, multiply its weights by $eta>0$. The negative symmetrization has positive diagonal blocks $S$ and $eta T$, and off-diagonal blocks of order $eta$. Its Schur complement is $eta T-O(eta^2)$, positive definite for small $eta$. Induction gives $D$.

At a positive equilibrium $a$, let $V(y)=sum_i d_i (y_i-a_i-a_i log(y_i/a_i))$. Its sublevels are compact in the open orthant and $dot(V)=(y-a)^top D B(y-a)<=-c norm(y-a)^2$. Compactness gives global existence. The squared distance is integrable and uniformly continuous because the vector field is bounded on the sublevel. Hence $y(t)->a$. Every positive trajectory eventually lies in $product_i [a_i/2,2a_i]$.

*Boundary targets in §3.* On a face with a target equilibrium $a>=0$, retain the entropy term for each $a_i>0$ and use $d_i y_i$ when $a_i=0$. The derivative gains the term
$ sum_(i: a_i=0) d_i y_i (r_i+(B a)_i). $
For $A -> B$ all species in the face are present at the target. For $B -> C$ the missing rate is $-5/4$, and for $E -> A$ the two missing rates are $-5/3$ and $-2$. The additional term is therefore nonpositive. The sublevel bounds all coordinates above and all target residents away from zero, so the same argument gives convergence.

*Proof of the obstruction theorem.* Suppose forbidden patterns of order at most $k$ characterize qualitative permanence on strongly connected admissible inputs. Some forbidden pattern embeds in our host, so its underlying graph is a forest. Complete each edge to an opposite-sign reciprocal pair and connect one vertex per component to a new root by such a pair. This bidirected tree is strongly connected and admissible. The same diagonal argument gives permanence, contradicting the proposed criterion. #h(1fr)$square$

The extra root allows the forbidden pattern itself to be disconnected. The argument uses only the bound on its order and therefore applies even if the proposed family is infinite.

#pagebreak()
= Formal verification

The #link(files + "Maths/LotkaVolterraObstructions.lean")[Lean development] proves Theorem 1 for arbitrary relay length. The #link(edition + "lotka-volterra-obstructions/proof.md")[proof notes] give the intermediate estimates. The links below point to the checked sources.

#block(inset: (left: 8pt), stroke: (left: 1pt + rgb("#426374")))[
  *The witness (§2).* The #link(proofs + "Family.lean")[integer coefficients and rate identities] give the system for every $m$, including $m=0$. The #link(proofs + "CyclePoints.lean")[cycle] consists of four orbits and their endpoints.

  *Attraction (§3).* The #link(proofs + "CycleAttractor.lean")[stability and basin theorems] give a nonempty open set of positive starts whose distance to the cycle tends to zero. A #link(proofs + "Theorem.lean")[separate argument] traps a weighted population product and proves that the least abundance tends to zero on an open set.

  *Small subgraphs (§4).* The #link(proofs + "BrokenOrder.lean")[convergence theorem] covers every compatible realization with a positive equilibrium on fewer than $m+3$ vertices. The #link(proofs + "StrongHosts.lean")[completion theorem] handles disconnected forbidden patterns. The #link(proofs + "PermanenceContract.lean")[equivalence of permanence definitions] includes global forward existence and eventual bounds for every positive solution.
]

*Reproduction.* The #link(edition + "lotka-volterra-obstructions/verify_lean.py")[replay script] builds the 61 proof modules, the #link(proofs + "Audit.lean")[axiom audit] and the entry module in a fresh directory. All 63 modules passed kernel replay without warnings. The #link(edition + "lotka-volterra-obstructions/verify.py")[arithmetic checks] include all seven deletions in §1. The general proof is independent of that finite check and of the six-species classification.

The audit covers 1,002 declarations, including 772 theorems. It permits only `propext`, `Classical.choice` and `Quot.sound`. The #link(edition + "lotka-volterra-obstructions/README.md")[reproduction instructions] specify the Lean version, dependency setup and commands for the kernel replay.

*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Claude Opus 5.5 provided limited input to the wider project.

#heading(numbering: none)[References]
#set text(size: 10.8pt)
#set par(leading: 0.54em, spacing: 0.60em)
#bib(1,[J. Hofbauer, R. Kon and Y. Saito. Qualitative permanence of Lotka–Volterra equations. _Journal of Mathematical Biology_ *57* (2008), 863–881. #link("https://doi.org/10.1007/s00285-008-0192-0")[doi:10.1007/s00285-008-0192-0]. #link("https://homepage.univie.ac.at/josef.hofbauer/08jmb.pdf")[Author’s copy].])
#bib(2,[M.-M. Beldiman and A.-D. Halanay. A five-species counterexample to the Hofbauer–Kon–Saito conjecture on qualitative permanence. #link("https://arxiv.org/abs/2610.38374v3")[arXiv:2610.38374v3] (2026).])
#bib(3,[T. J. Picou. #link(edition + "counterexample/paper.pdf")[A six-species counterexample to four-motif containment for qualitative permanence]. Research manuscript (2026).])
#bib(4,[T. J. Picou. #link(edition + "six-species-classification/paper.pdf")[Qualitative permanence with six species: a complete signed-graph census]. Research manuscript (2026). #link(files + "Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean")[Lean classification theorem].])
#bib(5,[J. Hofbauer. Heteroclinic cycles in ecological differential equations. _Tatra Mountains Mathematical Publications_ *4* (1994), 105–116. #link("https://homepage.univie.ac.at/josef.hofbauer/94tatra1.pdf")[Author’s copy].])
#bib(6,[K. Fathi. Odd-Cycle Frustration in Competitive Networks: An Exact Topology Characterization. Zenodo, v1 (2026). #link("https://doi.org/10.5281/zenodo.22165858")[doi:10.5281/zenodo.22165858].])
