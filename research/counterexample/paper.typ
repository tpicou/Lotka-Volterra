// Compile from this directory with: typst compile paper.typ
#set document(
  title: "A six-species counterexample to four-motif containment for qualitative permanence",
  author: ("Theodore J Picou",), date: datetime(year: 2026, month: 12, day: 23),
)
#set page(paper: "us-letter", margin: (x: 1.0in, top: 0.88in, bottom: 0.85in),
  numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.66em, spacing: 0.9em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.1em, below: 0.6em)
#show heading.where(level: 1): set text(size: 16pt)
#show heading.where(level: 2): set text(size: 12pt)
#show math.equation.where(block: true): set block(above: 0.68em, below: 0.68em)
#let diff = $∂$
#let bib(n, body) = block(inset: (left: 1.55em), above: 5pt,
  [#h(-1.55em)#box(width: 1.55em)[#n.]#body])
#let headrule = table.hline(stroke: 0.6pt)
#let thinrule = table.hline(stroke: 0.3pt)

#align(center)[
  #text(20pt, weight: "semibold")[A six-species counterexample to four-motif\
  containment for qualitative permanence]
  #v(0.45em)
  #text(12pt)[Theodore J Picou]
  #v(0.2em)

]
#v(0.65em)
*Abstract.* Beldiman and Halanay ask whether every higher-dimensional counterexample to qualitative permanence satisfying the cycle conditions of Hofbauer, Kon and Saito contains one of four five-species sign patterns. We give a six-species system whose interaction graph has no directed triangle and whose boundary contains an asymptotically stable heteroclinic cycle. Subdividing one positive interaction preserves the equilibrium equations of the five-species seed while eliminating all four motifs. Three connecting faces admit diagonal Lyapunov functions. On the fourth, a logarithmic identity gives exponential decay of the disappearing species. Exact rational invasion rates establish attraction from the interior. On an open basin containing strictly positive initial states, the least of the six densities tends to zero.

= Introduction

Suppose we know which species benefit or inhibit each other, but we do not know the strengths of the interactions. Suppose also that the community admits an equilibrium with every species present. Can the signs alone guarantee that populations starting at positive densities eventually stay bounded above and away from zero? Qualitative permanence asks for this guarantee for every choice of coefficients admitting such an equilibrium. The bounds may depend on the coefficients but must work for all positive initial states.

Hofbauer, Kon and Saito [1] found a necessary restriction on feedback. With negative self-interactions, each simple directed cycle of length at least two must contain exactly one negative arrow. They conjectured that this restriction suffices. Beldiman and Halanay [2] constructed a five-species counterexample and asked a more local question. Must every larger counterexample passing the cycle tests contain one of four five-species diagrams? If so, a search through groups of five species would detect every remaining failure of the sign guarantee.

We answer their question in dimension six. Beldiman and Halanay suggested looking at longer feedback loops [2, §6]. Their own six-species example retains the original five-species motif. We instead replace one positive arrow by a path through a sixth species. Every candidate motif contains a directed triangle. The replacement removes the only such triangle in the original diagram.

The difficulty is dynamical. At an equilibrium with species 6 present, solving for its density recovers the original equations. Along a trajectory the sixth species evolves at its own finite rate. We must show that orbits still join the four boundary equilibria in order and that the cycle attracts positive trajectories.

Section 2 gives the construction and invasion rates. Sections 3–4 prove convergence on the connecting faces. Section 5 completes the cycle and proves attraction using published stability criteria. A separate Lean proof establishes attraction directly, including an open basin meeting the positive orthant. Both AnTT kernels in #link("https://github.com/tpicou/Lotka-Volterra/tree/8b01abba8e37eb08196c1f62a7300107668ad38c/verification/rattle/paper-1/")[Rattle] checked translations of 44 Lean results (§6.1).

== The six-species counterexample

On $X=RR_(>=0)^6$ consider the Lotka–Volterra equation
$ dot(x)_i = x_i f_(i)(x), quad f_(i)(x) = r_i + sum_(j=1)^6 a_(i j) x_j. $
An interaction matrix is qualitatively permanent if, for every realization of its sign pattern and every compatible growth vector admitting a positive equilibrium, the system is permanent. Permanence requires a common $delta>0$ such that every positive solution has $liminf_(t->infinity) x_(i)(t) >= delta$ and $limsup_(t->infinity) x_(i)(t) <= 1/delta$ for every $i$ [1, Def. 2.1]. For a negative diagonal, (C1) requires every simple interaction-cycle product of length at least two to be nonpositive. Condition (C2) requires every negative product to have precisely one negative factor.

*Theorem 1.* The matrix and growth vector
$ A = mat(-1,1,2,0,0,0; -2,-2,0,12,0,0; -1,0,-1,0,0,0;
  0,0,0,-1,-24,0; 0,0,0,0,-1,1; 0,12,0,0,0,-1), quad
  r = mat(1;3;3;1;-3;1) $
give a system with a strictly positive equilibrium and an asymptotically stable heteroclinic cycle in $diff X$. Its sign pattern satisfies (C1) and (C2), has negative diagonal, and contains none of the four motifs in [2, §6]. Thus the proposed containment property fails in dimension six.

= Construction and cycle data

The five-species matrix in [2, Thm. 1.2] has a positive edge $2 -> 5$. Replace it with $2 -> 6 -> 5$. When species 6 is present at an equilibrium, its zero growth condition gives $x_6=1+12x_2$. The new rate $f_5=-3+x_6-x_5$ then reduces to the seed rate $-2+12x_2-x_5$. The sixth species has unit self-regulation. We retain its differential equation throughout the proof of the connections.

In the convention $a_(i j)$ for the effect of $j$ on $i$, the only nonzero simple cycle products, up to cyclic rotation, are
$ a_(1 2) a_(2 1)=-2, quad a_(1 3) a_(3 1)=-2, quad
  a_(2 4) a_(4 5) a_(5 6) a_(6 2)=-3456. $
Indeed, species 3 has species 1 as its only neighbor. A simple cycle through 1 therefore closes along one of its two reciprocal pairs. The remaining edges form the single directed loop $2 -> 6 -> 5 -> 4 -> 2$. Each product has one negative factor. Each motif in [2, §6] contains a directed triangle. An injective map preserving all nonzero signed entries would preserve such a triangle even if a zero motif entry mapped to a nonzero interaction. Our graph has none.

Direct substitution gives $r+A x^star=0$ for
$ x^star = 1/10376 (24797,1759,6331,1832,356,31484)^top. $
*Boundary communities.* At the interior equilibrium every species has zero per-capita growth. On the boundary only the resident species must satisfy those equations. The signs of the remaining rates tell us which absent species can invade.

For an index set $I$, let $X_I$ denote the face where species outside $I$ vanish. Subscripts on $E$ list the positive coordinates of the equilibrium. The four nodes below are arranged in their cyclic order. The table records every invasion rate $lambda_(j)(E)=f_(j)(E)$ of an absent species. All resident rates vanish.

#align(center)[#table(columns: (auto, auto, auto), align: (left, left, left),
  inset: (x: 5pt, y: 4.5pt), stroke: none, headrule,
  table.header([*Node*], [*Coordinates*], [*Absent species and rates*]), thinrule,
  [$E_136$], [$(7/3,0,2/3,0,0,1)$], [$2: -5/3, quad 4: 1, quad 5: -2$],
  [$E_1346$], [$(7/3,0,2/3,1,0,1)$], [$2: 31/3, quad 5: -2$],
  [$E_1246$], [$(17/4,13/4,0,1,0,40)$], [$3: -5/4, quad 5: 37$],
  [$E_1256$], [$(5/4,1/4,0,0,1,4)$], [$3: 7/4, quad 4: -23$], headrule)]

For example, at $E_136$ only species 4 has a positive invasion rate. Its arrival leaves all three residents present at $E_1346$. There the rate of species 2 has changed sign, and it becomes the next invader. Reading down the table gives the four distinct invaders $4,2,5,3$.

The table alone does not determine where the invading trajectories go. To construct a connection from $E_I$ to $E_J$, we prove that every solution in the relative interior of $X_(I union J)$ tends to $E_J$. Sections 3 and 4 give these four convergence results.

All nonnegative initial states give bounded forward trajectories. Bound species 3 and 4 first by scalar logistic comparison. The rates for species 2, 6, 5 and 1 then give upper bounds in that order. For example, if $x_4<=B_4$ then $f_2<=3+12 B_4-2x_2$. Each coordinate is its initial value times the exponential of its integrated rate. This preserves zeros and positivity, and boundedness excludes finite forward escape.

= Three faces with diagonal Lyapunov functions

The invasion rates tell us which species can enter each community. To identify the destination of an invading orbit we need a convergence argument on the face where it travels. Three faces admit the same argument with different diagonal weights.

For $K subset {1,2,3,4,5,6}$, put $B=A_(K K)$. Let $D$ be a positive diagonal matrix and write $H=-(D B+B^top D)$. The following three choices make $H$ positive definite. Entries of $D$ are listed in increasing species order.

#align(center)[#table(columns: (auto, auto, auto), align: left, stroke: none,
  inset: (x: 12pt, y: 4pt), headrule,
  table.header([*Face*], [*Diagonal of* $D$], [*Target*]), thinrule,
  [$K_1={1,3,4,6}$], [$(1,2,1,1)$], [$E_1346$],
  [$K_2={1,2,3,4,6}$], [$(1,1/2,2,36,1/144)$], [$E_1246$],
  [$K_3={1,2,3,5,6}$], [$(1,1/2,2,1/144,1/144)$], [$E_136$], headrule)]

For $K_1$, $H="diag"(2,4,2,2)$. On each of $K_2$ and $K_3$, species 1 and 3 split off as positive scalar blocks 2 and 4. The remaining blocks in orders $(2,4,6)$ and $(2,5,6)$, respectively, are
$ mat(2,-6,-1/12; -6,72,0; -1/12,0,1/72), quad
  mat(2,0,-1/12; 0,1/72,-1/144; -1/12,-1/144,1/72). $
In the first block, eliminating coordinates 4 and 6 gives the positive pivot $2-36/72-(1/144)/(1/72)=1$. In the second, eliminating 5 and then 6 gives the pivots $1/96$ and $4/3$. Hence all stated restrictions are positive definite.

Let $z$ denote the target in the table and let $x$ start in the relative interior of its face. Use the nonnegative function
$ V(x)=sum_(i in K) d_i v(x_i,z_i), quad
  v(u,a)=cases(u-a-a log(u/a) & "if" a>0, u & "if" a=0). $
Because $f$ is affine and the target has zero resident rates, differentiation gives, with $w=(x-z)_K$,
$ dot(V)=sum_(i in K, z_i=0) d_i x_i f_(i)(z)-1/2 w^top H w. $
The first target fills $K_1$. The second target loses species 3 with rate $-5/4$. At the third target the corresponding rates for 2 and 5 are $-5/3$ and $-2$. Thus in each case $dot(V)<=-c norm(w)^2$ for some $c>0$.

Integration gives $integral_0^infinity norm(w(t))^2 dif t < infinity$. Boundedness of the state and its polynomial vector field bounds the derivative of $norm(w)^2$. If a nonnegative uniformly continuous function with finite integral had arbitrarily late peaks above a positive threshold, disjoint intervals of fixed length around those peaks would give an infinite integral. Hence $w(t)->0$ on all three faces. The restriction of $D$ for $K_3$ to species $1,2,5,6$ will also control the fourth face.

= The face containing the four-edge feedback loop

On $K={1,2,4,5,6}$ we have $x_3=0$. The connection from $E_1246$ to $E_1256$ requires species 4 to disappear as species 5 invades. Once we control the decay of species 4, the last diagonal estimate of §3 will apply to the remaining species. To obtain that control, we combine the per-capita growth rates so that all density terms except the one involving species 4 cancel. For any trajectory in the relative interior of $X_K$, set
$ H_0(x) = (x_1^144 x_4)/(x_2^72 x_5^24 x_6^24). $
Differentiating its logarithm and collecting terms gives the exact identity
$ (dif)/(dif t) log H_0(x(t))
  &=144 f_1 - 72 f_2 + f_4 - 24 f_5 - 24 f_6 \
  &=-23-865x_4. $
For example, the $x_6$ contribution from $-24 f_5$ cancels that from $-24f_6$. The $12x_4$ term in $f_2$ and the self-interaction in $f_4$ together give the coefficient $-865$.

It follows that $H_0(x(t))<=H_0(x(0)) exp(-23t)$. The upper bounds for $x_2,x_5,x_6$ from §2 apply on this face. Here $f_1=1+x_2-x_1>=1-x_1$, giving the positive lower bound $x_1(t)>=min(x_1(0),1)$. Solving the expression for $H_0$ for $x_4$ yields, with $C$ depending on the initial state,
$ 0 < x_4(t) <= C exp(-23t), quad integral_0^infinity x_4(t) dif t < infinity. $

*Convergence of the remaining species.* Write $J={1,2,5,6}$, $y=x_J$ and $z=(5/4,1/4,1,4)^top$. The reduced four-species system has equilibrium $z$. Use $D="diag"(1,1/2,1/144,1/144)$ and the function $W=sum_(i in J)d_i v(x_i,z_i)$ with indices on $z$ understood in species order. The only input from species 4 into this subsystem is $12x_4$ in $f_2$. By positive definiteness on $J$ and the upper bound for $x_2$, there exist $c>0$ and $C'>0$ with
$ dot(W) &<= -c norm(y-z)^2+12 d_2 (x_2-1/4)x_4 \
         &<= -c norm(y-z)^2+C' x_4. $
Integrating, using $W>=0$ and the integrability of $x_4$, gives $integral_0^infinity norm(y(t)-z)^2 dif t < infinity$. The same bounded-derivative argument as in §3 now gives $y(t)->z$. Together with the extinction estimate for $x_4$, this proves convergence to $E_1256$ throughout the relative interior of $X_K$.

*Existence of the connections.* At each node the resident block $J_E="diag"(E_I)A_(I I)$ is Hurwitz. Indeed, its Lyapunov matrix $D_I "diag"(E_I)^(-1)$ gives the strictly negative symmetric part $D_I A_(I I)+A_(I I)^top D_I$ by §3. The full Jacobian is block triangular with resident block $J_E$ and the absent-species rates on the remaining diagonal. Each source therefore has a one-dimensional unstable manifold.

= Attraction in the orthant

In the invariant face consisting of the source residents and its sole invader, the unstable direction has a nonzero invader component. Its positive branch has all coordinates of that face positive. Face invariance and uniqueness identify this branch with the corresponding branch in the full system [2, Lem. 3.1]. Sections 3 and 4 identify all four forward limits. We have constructed a compact heteroclinic cycle $Gamma$ with itinerary
$ E_136 -> E_1346 -> E_1246 -> E_1256 -> E_136. $

The first connection can also be read off explicitly. Its residents $(x_1,x_3,x_6)=(7/3,2/3,1)$ remain constant and $x_4(t)=1/(1+exp(-t))$.

The characteristic matrix has one row per node and one column per species, with entry $f_(j)(E)$ and zero for a resident. Species 1 and 6 are present throughout, so their columns are zero. In the order $(4,2,5,3)$ the remaining columns give
$ C=mat(1,-5/3,-2,0; 0,31/3,-2,0; 0,0,37,-5/4; -23,0,0,7/4). $
Every row and remaining column contains exactly one positive entry. This is simplicity in the sense of [2, §2]. The resident block estimates and nonzero absent rates give internal stability and hyperbolicity. Proposition 2.3 of [2] therefore gives asymptotic stability of $Gamma$ relative to $diff X$. The Lean theorem #raw("witness_boundary_attracts") proves boundary attraction directly for this flow by controlling exits from each saddle neighbourhood. Geometrically, a facet lacking one of the four invaders cuts the cyclic itinerary into directed paths ending in equilibria stable on that facet. The facets lacking species 1 or 6 miss the compact cycle.

A positive trajectory starts off the boundary. To see why it can approach the cycle, we look for a single weighting of the four invaders that gives a strictly negative weighted growth rate at every node. To pass from the boundary to $X$, let $q=(200,17,88,2620)^top$. Direct multiplication yields
$ C q=(-13/3,-1/3,-19,-15)^top. $
For $p=-q$, all entries of $p$ are strictly negative and all entries of $C p$ are strictly positive. The zero columns may be reinstated with arbitrary negative weights. Hofbauer's attraction theorem [3, Thm. 1(b)], also stated in [2, Thm. 2.2], applies to the boundary-asymptotically-stable cycle. It gives Lyapunov stability and attraction of a relative neighborhood of $Gamma$ in the entire orthant.

Every such neighborhood contains strictly positive initial states. Along an attracted interior trajectory the distance to $Gamma$ tends to zero. Since $min_i x_i$ is continuous, vanishes on $Gamma$, and is Lipschitz in the maximum norm, $min_i x_(i)(t)->0$. Finitely many coordinates imply that one has liminf zero, which contradicts permanence. The strictly positive equilibrium makes this realization admissible in the definition of qualitative permanence. Together with the triangle obstruction this proves Theorem 1. #h(1fr)$square$

= Discussion and reproducibility

The substitution in §2 explains why the new system has the expected equilibria. What takes its place away from equilibrium? On the face containing the longer feedback loop, the logarithmic identity in §4 cancels the contribution of the changing sixth density. The remaining terms force species 4 to disappear on that face. This step recovers the connection most directly affected by the subdivision.

The conclusion in the full community is different. The least density tends to zero on an open set of positive starts, and the species attaining that minimum can change along the cycle. This suffices to refute a common positive lower bound. The positive equilibrium itself gives a trajectory on which all six densities remain constant.

*Related constructions.* Fathi's construction [4, Thm. 6.2] inserts two fast logistic species into a competitive system satisfying a permanence and global-attraction certificate. Our seed has mixed off-diagonal signs and our added species evolves on a fixed unit time scale. Bortolan, Kalita, Langa and Moura give sufficient conditions for acyclicity, including generalized strict diagonal dominance [5]. In the present loop the product of edge magnitudes divided by the product of the diagonal magnitudes is $3456/2=1728$, which rules out that dominance condition.

*Scope.* The four motifs miss this example. Could a larger catalogue capture all failures in dimension six? Could a single bound on motif size work in every dimension? Companion papers give different answers. The #link("https://github.com/tpicou/Lotka-Volterra/blob/a16c3d0f735caef6be627c5c45158d68fb929c21/research/six-species-classification/paper.pdf")[six-species classification] gives 49 minimal obstructions after the cycle test. The #link("https://github.com/tpicou/Lotka-Volterra/blob/a16c3d0f735caef6be627c5c45158d68fb929c21/research/lotka-volterra-obstructions/paper.pdf")[unbounded obstruction theorem] uses longer paths to defeat every fixed size bound. The argument here is independent of both results.

#pagebreak(weak: true)
== Formal verification

The theorem #raw("six_species_counterexample") takes no hypotheses. It constructs the global forward flow and four connecting orbits, proves boundary attraction, and transfers attraction to the full orthant by contraction of a weighted product of species densities. A #link("https://github.com/tpicou/Lotka-Volterra/blob/e96d54a685e62f3bbcd4cf03a542768bf6458aaa/Maths/Counterexample/Counterexample.lean")[corollary] proves that the least density tends to zero throughout an open basin meeting the strictly positive orthant. The #link("https://github.com/tpicou/Lotka-Volterra/blob/e96d54a685e62f3bbcd4cf03a542768bf6458aaa/Maths/Counterexample/Permanence.lean")[ecological formulation] also requires a global positive solution from every positive initial state. The theorem #raw("witness_fails_common_permanence") proves failure for the given system and its sign pattern under this definition.

*Reproduction.* All 20 modules passed kernel replay without warnings. See the #link("https://github.com/tpicou/Lotka-Volterra/blob/e96d54a685e62f3bbcd4cf03a542768bf6458aaa/research/counterexample/LEAN.md")[Lean 4.34.1 instructions]. Run #raw("python3 research/counterexample/verify.py") for the rational checks and all 2,880 motif injections.

*Independent check.* Both AnTT kernels in #link("https://github.com/tpicou/Lotka-Volterra/tree/main/verification/rattle/paper-1/")[Rattle] checked translations of 40 results and four additional invasion-graph lemmas. The printed Lean statements agree across versions 4.34.1 and 4.35.0. We compared the checked statements and their definitions with the original claims. This comparison relies on mathematical review. The record lists the classical assumptions and native arithmetic used by AnTT.

*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Claude Opus 5.5 provided limited input to the wider project.

#heading(numbering: none)[References]
#bib(1,[J. Hofbauer, R. Kon and Y. Saito. Qualitative permanence of Lotka–Volterra equations. _Journal of Mathematical Biology_ *57*, 863–881 (2008). #link("https://doi.org/10.1007/s00285-008-0192-0")[doi:10.1007/s00285-008-0192-0].])
#bib(2,[M.-M. Beldiman and A.-D. Halanay. A five-species counterexample to the Hofbauer–Kon–Saito conjecture on qualitative permanence. #link("https://arxiv.org/abs/2610.38374v3")[arXiv:2610.38374v3] (2026), §§2, 5, 6 and Appendix A.])
#bib(3,[J. Hofbauer. Heteroclinic cycles in ecological differential equations. _Tatra Mountains Mathematical Publications_ *4*, 105–116 (1994). #link("https://homepage.univie.ac.at/josef.hofbauer/94tatra1.pdf")[Author's copy].])
#bib(4,[K. Fathi. Odd-Cycle Frustration in Competitive Networks: An Exact Topology Characterization. Zenodo (2026). #link("https://doi.org/10.5281/zenodo.22165858")[doi:10.5281/zenodo.22165858].])
#bib(5,[M. C. Bortolan, P. Kalita, J. A. Langa and R. O. Moura. Preventing cycles in Lotka–Volterra systems. #link("https://arxiv.org/abs/2611.26473v1")[arXiv:2611.26473v1] (2026).])
