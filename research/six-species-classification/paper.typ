// Compile from the classification directory with: typst compile paper.typ
#set document(title: "Qualitative permanence with six species: a complete signed-graph census",
  author: ("Theodore J Picou",))
#set page(paper: "us-letter", margin: (x: 0.92in, top: 0.76in, bottom: 0.8in), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.7pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.78em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 16pt)
#show link: set text(fill: rgb("#244d66"))
#let base = "https://github.com/tpicou/Lotka-Volterra/blob/ac2ef5e6490f228841a1032f68b1ef6776b4c3eb/research/six-species-classification/"
#let source(name, body) = link(base + name, body)
#let supp(body) = source("supplement/supplement.pdf", body)
#let fmt(n) = {
  let s = str(n)
  if s.len() <= 3 { s } else { fmt(int(s.slice(0, -3))) + "," + s.slice(-3) }
}
#let table-rows = csv("census.tsv", delimiter: "\t").slice(1).map(r => r.map(int)).filter(r => r.at(0) == 6)
#let count(rs, i) = rs.fold(0, (n, r) => n + r.at(i))
#let pos = table-rows.filter(r => r.at(3) == 8)
#let gap = table-rows.filter(r => r.at(3) == 0)
#let neg = table-rows.filter(r => r.at(3) != 8 and r.at(3) != 0)
#let density = csv("census-edges.tsv", delimiter: "\t").slice(1).map(r => r.map(int))
#let total = count(density, 3)
#let seeds = csv("minimal-obstructions.tsv", delimiter: "\t").slice(1)
#let main-table = table.with(stroke: none, inset: (x: 6pt, y: 3.5pt))
#let line = table.hline(stroke: 0.45pt)

#align(center)[
  #text(size: 22pt, weight: "semibold")[Qualitative permanence with six species] \
  #text(size: 15pt)[A complete signed-graph census] \
  #v(0.35em)
  Theodore J Picou \

]
#v(0.5em)
*Abstract.* We give a computer-assisted classification determining which six-species Lotka–Volterra interaction diagrams guarantee permanence whenever a strictly positive equilibrium exists. With negative self-interactions, the criterion is that every simple directed cycle of length at least two has exactly one negative edge and that the diagram avoids 49 minimal signed subgraphs. Of the #fmt(count(table-rows,5)) classes satisfying the cycle condition, #fmt(count(pos,5)) are qualitatively permanent. The proof combines constructions of boundary attractors, estimates for invasion growth on recurrent communities, and an exhaustive finite census.

= Introduction

An equilibrium with all species present is compatible with two quite different observations. Starting from other positive abundances, all species may eventually stay safely above zero, or the community may spend longer and longer near states in which one species is missing. Can the signs of the interactions distinguish the two possibilities when the strengths of those interactions are unknown?

Consider the system
$ dot(x)_i = x_i g_(i) (x), quad g_(i) (x) = r_i + sum_(j=1)^6 A_(i j) x_j, quad A_(i i) < 0. $
An arrow $j -> i$ has the sign of $A_(i j)$. Zero means that the arrow is absent. Fix the signs. We call the diagram *qualitatively permanent* if, for every such $A$ and every $r$ with $r+A z=0$ for some $z>0$, every positive initial state gives a solution for all forward time and there are $0<eta<M$ such that each of these trajectories eventually lies in $[eta,M]^6$. The bounds may depend on the realization. The entry time may also depend on the initial state.

*Classification theorem.* A six-species diagram is qualitatively permanent if and only if (i) each simple directed cycle of length at least two contains exactly one negative edge, and (ii) none of the #seeds.len() patterns in Appendix~#ref(<catalogue>, supplement: none) embeds as a signed subgraph. An embedding is an injection preserving every specified signed arrow. Additional arrows are allowed.

*Edge-deletion corollary.* Deleting any set of off-diagonal arrows from a qualitatively permanent six-species diagram preserves qualitative permanence. The positive-equilibrium premise applies to each realization of the reduced diagram.

_Proof._ Every surviving cycle retains its signs, so (i) still holds. An embedding of a forbidden pattern after deletion would also be an embedding before deletion, contradicting (ii).

Hofbauer, Kon and Saito [1] proved the necessity of (i) and its sufficiency through dimension three. Beldiman and Halanay [2] gave a five-species counterexample and identified four minimal five-species candidates. At six species even avoidance of all four permits boundary attraction. We first describe a realization that exhibits this failure. We then prove why finite tests on boundary communities can certify the opposite verdict for an entire sign class. The census assembles the two kinds of evidence.

#pagebreak()
= What a negative certificate proves

Subdivide the positive arrow from species 2 to species 5 in a five-species obstruction, using species 6 as a relay. In the integer realization [3] the per-capita growth rates are
$ g(x) = mat(
  1 - x_1 + x_2 + 2x_3;
  3 - 2x_1 - 2x_2 + 12x_4;
  3 - x_1 - x_3;
  1 - x_4 - 24x_5;
  -3 - x_5 + x_6;
  1 + 12x_2 - x_6
). $
At an equilibrium containing species 6, substitution recovers $g_5=-2+12x_2-x_5$. The positive equilibrium is $frac(1,10376) (24797,1759,6331,1832,356,31484)$. There are two reciprocal pairs and one directed four-cycle. Each has one negative edge. There is no directed triangle, whereas each of the four five-species motifs contains one.

Write $E_I$ for the equilibrium on the residents listed in $I$. The flow on the extinction boundary has four connections:
$ E_(136) -> E_(1346) -> E_(1246) -> E_(1256) -> E_(136). $
For example, $E_(136)=(7/3,0,2/3,0,0,1)$. Of the missing species, only species 4 has positive growth there. It enters along the first connection. On three connecting faces a diagonal Lyapunov estimate gives convergence to the target. On the remaining face a logarithmic derivative forces species 4 to decay and the remaining residents converge. The characteristic-matrix estimate has strict margins $13/3,1/3,19,15$. The cycle attracts an open set containing positive initial states. Along each such trajectory $min_i x_(i) (t) -> 0$. This disproves qualitative permanence and identifies a six-species obstruction. The #supp[technical supplement, “A six-species counterexample”], and the #link("https://github.com/tpicou/Lotka-Volterra/tree/ac2ef5e6490f228841a1032f68b1ef6776b4c3eb/research/counterexample")[standalone proof] give the connecting orbits and the attraction argument.

*From witnesses to forbidden subgraphs.* Four generators are five-species motifs, 37 are minimal relay extensions, and eight more are six-species witnesses. For simple attracting cycles with strict margins, sufficiently small extra coefficients of the prescribed signs preserve coexistence and the attracting boundary dynamics. Relay constructions obtain a fast resident that tracks the required input. Other witnesses require their own extension arguments: for example, a perturbation can break the invariant synchrony plane used to construct one witness. The proof for that generator controls the added transverse motion. The terminal-component witness instead uses a boundary trapping estimate. These arguments establish failure for every admissible diagram containing a generator. The supplement gives the separate hypotheses and estimates for #source("RELAYS.md")[relays], #source("CLONE-EXTENSIONS.md")[synchrony] and #source("TERMINAL-ATTRACTION.md")[terminal attraction].

#pagebreak()
= From a boundary trajectory to finite data

Fix a realization satisfying the cycle condition and having a positive equilibrium. Its flow has a compact absorbing set, and every principal minor of $-A$ is positive [1]. For a nonempty proper support $S$, solve the resident equations and extend the solution by zeros:
$ y^S_S = -A_(S S)^(-1) r_S, quad y^S_(S^c)=0, quad lambda(S)=r+A y^S. $
The open face is feasible when all its resident coordinates in $y^S$ are positive. At the origin take $y^emptyset=0$. On a compact invariant resident set in the open face, integrating the logarithmic equations gives
$ A_(S S) (1/T integral_0^T x_(S) (t) dif t - y^S_S)
    = (log x_(S) (T) - log x_(S) (0))/T. $
The right-hand side tends uniformly to zero. Thus oscillating residents give the same mean growth vector $lambda(S)$ as their face equilibrium.

*Boundary reduction.* Suppose the resident decomposition holds in each proper facet. If permanence fails, some recurrent boundary component admits nonnegative masses $w_S$ on its resident sets such that
#set math.equation(numbering: "(1)")
$ sum_S w_S=1, quad sum_S w_S lambda_(i) (S) <= 0 quad (i=1, dots, 6). $ <saturation>
#set math.equation(numbering: none)

To see the origin of the inequalities, failure of uniform persistence gives interior trajectories whose limit sets approach the boundary. A compact limit of those sets is invariant and internally chain transitive. On suitable long late segments, the mean of $g_i$ is the increment of $log x_i$ divided by the segment length. Compact absorption bounds the final log abundance above. Choosing the segment long compared with all six starting log abundances gives a limiting invariant probability with all six means nonpositive. Recurrence assigns zero mass to orbits connecting distinct resident sets. Taking the masses of the resident sets in that probability and applying the preceding averaging identity gives @saturation.

The face induction is needed here. A connection from $S$ to $T$ can gain a species only at strictly positive source growth. A lost species has nonpositive target growth. For a zero source rate, eliminating the resident equations and using the principal-minor sign property rules out departure in that direction. Acyclicity on a proper facet orders its resident sets and yields their Morse decomposition. Inside a chain-transitive set the actual connections between multiple resident sets form a strongly connected graph. On a single proper support the absent-species rate vector equals the Schur complement of the resident block in $-A$ applied to $z_(S^c)>0$. This complement is a P-matrix, so at least one rate is positive. These facts restrict the possible *joint* supports of the masses in @saturation. The full proof, including compactness, the log estimates at zero and the induction hypotheses, is in #source("proofs/boundary-measures.typ")[“From resident faces to return measures”] in the supplement. This use of invasion graphs builds on [4].

#pagebreak()
= A positive certificate with possible recurrent cycles

Consider the following recipient rows, in the same convention as the theorem:
#align(center, raw("-000+- / 0--000 / 0+-00+ / 0+0--- / 000+-0 / +0-++-"))
Here the strengths vary over all values of the specified signs. The finite calculation checks whether any such values permit @saturation. Each actual elementary cycle must satisfy all the sign inequalities of its connections for one realization. Enumerate candidate cycles, discarding a branch only when its necessary conditions are inconsistent. Join overlapping cycles whose requirements can coexist with the designated cycle. This step covers a measure whose positive masses occur on several cycles. All four surviving records for these rows have full union of species; no candidate cycle survives within a proper facet.

Encode a resident set $S$ by $sum_(i in S) 2^(i-1)$. The following are the component supports after assembly. The middle column ranges over all ways of assigning strictly positive mass to a nonempty subset of that record. Counts are per record.

#align(center, main-table(columns: (auto, auto, auto), align: (left,right,right),
  line, table.header([*Possible faces*], [*Subsets*], [*Solver queries*]), line,
  [33, 35, 42, 44, 56], [31], [2],
  [41, 42, 44, 56], [15], [1],
  [24, 25, 33, 35, 42, 44], [63], [4],
  [24, 25, 41, 42, 44], [31], [2], line,
  [*Total*], [*140*], [*9*], line))

In the first record, species 3 has positive growth on both faces 33 and 42. Any probability concentrated on these two therefore violates @saturation. A more demanding subset is $33,42,44,56$. Species 5 occurs only on face 56, so its weighted mean lies strictly between zero and its abundance on 56. The same positive masses average every linear observation of the face populations. If one observation lies strictly above its mean somewhere, it lies strictly below it elsewhere. Multiplication by a shared positive interaction magnitude also preserves the order of abundances across faces. These requirements connect inequalities in different growth rows.

The exact preliminary tests discharge 131 subset occurrences. For the remaining nine the checker encodes necessary linear constraints on populations, scaled inputs and their common mean. Substituting an actual mixture and the original coefficients would satisfy all of them. Each formula is infeasible, as verified by Z3 and proof-checking cvc5. Thus @saturation is impossible, proving the universal positive verdict. The #source("readers-guide.md")[reader’s guide] gives the replay for the canonical key #raw("369c22320:248022000"). The #supp[technical supplement] gives the general comparison identities and the other certificate methods.

#pagebreak()
= Exhaustion and discussion

To count diagrams up to simultaneous relabelling, start from the unsigned directed supports. On each support impose exactly one negative arrow per simple cycle; the remaining intercomponent arrows have independent signs. Burnside averaging over support automorphisms counts each sign class once. The positive tests process strongly connected components in an order from sources to sinks. If the upstream species persist, their mean under any relevant invariant measure equals their part of the full equilibrium, by the resident equations. The downstream certificates can therefore use the resulting mean input even when the upstream species oscillate. The #source("proofs/component-transfer.typ")[component-transfer proof] supplies the support-wise growth estimates for driven populations.

The census checks signed embeddings on the negative side and sufficient permanence certificates on the positive side. It rejects conflicting certificates. The resulting partition is

#align(center, main-table(columns: (auto,auto), align: (left,right), line,
  table.header([*Outcome up to relabelling*], [*Classes*]), line,
  [Violate the necessary cycle condition], [#fmt(total - count(table-rows,5))],
  [Admissible and contain an obstruction], [#fmt(count(neg,5))],
  [Admissible and certified permanent], [#fmt(count(pos,5))],
  [Admissible with neither verdict], [#fmt(count(gap,5))], line,
  [*All six-species diagrams*], [*#fmt(total)*], line))

The zero in the fourth row completes sufficiency: every admissible graph avoiding the generators has a positive certificate. Necessity follows from the cycle condition and the witness and extension arguments. Independent enumeration recovers the admissible total. The deletion audit checks all 20,303 strict edge subsets of the generators. The input tables, algorithms and reproduction commands are in the #source("census.md")[census record].

*Discussion.* The classification gives a decision from signs alone, under the positive-equilibrium hypothesis. An obstruction admits a realization in which a positive trajectory approaches the boundary arbitrarily closely at arbitrarily late times. The positive verdict is stronger in its quantifiers and permits oscillating communities. Boundary cycles are relevant to both conclusions: the relay example realizes an attracting cycle, whereas in the positive example the faces of a possible cycle cannot support a nonpositive mean for every species. Testing disconnected communities together can obscure this distinction. In larger dimensions both the obstruction list and exhaustion require a new argument.

*Verification.* In the companion source, revision #raw("bc45ebaa841f"), Lean checks the graph decision, minimality of the catalogue as a graph test, and necessity of nonpositive cycle products. It proves global existence, a boundary-measure reduction, and transfer of ordered and common-weight invasion tests across components. It proves both implications for blocks of size at most two in topological order (#fmt(count(table-rows.filter(r => r.at(1) <= 2),5)) admissible classes in the census), three named obstructions including the explicit counterexample, and permanence for 36 of the 680 difficult positive classes in the #source("lean-coverage.tsv")[class index]. A kernel proof of the full classification remains open. The remaining steps include resident-graph localization, negative witnesses and their extensions, and the external certificates and census.
#pagebreak()
#counter(heading).update(0)
#set heading(numbering: "A.")
= Catalogue of minimal signed obstructions <catalogue>

Read each string as recipient rows separated by slashes, with species numbered from 1. A zero places no restriction when testing for a signed embedding. A five-species pattern can embed on any five of the six vertices. For a relay, the identifier records its parent motif and the common source or target used in routing. The strings give the complete test independently of these names. The #source("minimal-obstructions.tsv")[machine-readable catalogue] supplies these same rows to the deletion audit.

#let show-seeds(entries) = {
  set text(size: 9.6pt)
  main-table(columns: (auto, auto), align: (left,left), inset: (x: 5pt,y: 2.1pt), line,
    table.header([*Generator*], [*Recipient rows*]), line,
    ..entries.map(r => (raw(r.at(0)), raw(r.at(2)))).flatten(), line)
}
#align(center, show-seeds(seeds.slice(0,21)))
#pagebreak()
#text(size: 14pt, weight: "semibold")[Catalogue of minimal signed obstructions (continued)]
#align(center, show-seeds(seeds.slice(21)))

*Use of computational tools.* Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, carried out much of the mathematical investigation, developed proofs and verification code, and drafted the manuscript. Anthropic’s Claude Opus 5.5 contributed two local Lean results used for certificate family B01.

#heading(numbering: none)[References]
#set text(size: 10.6pt)
[1] J. Hofbauer, R. Kon and Y. Saito. Qualitative permanence of Lotka–Volterra equations. #emph[Journal of Mathematical Biology] 57 (2008), 863–881. #link("https://doi.org/10.1007/s00285-008-0192-0")[Article].

[2] M.-M. Beldiman and A.-D. Halanay. A five-species counterexample to the Hofbauer–Kon–Saito conjecture on qualitative permanence. #link("https://arxiv.org/abs/2610.38374v3")[arXiv:2610.38374v3].

[3] T. J. Picou. A six-species counterexample to four-motif containment for qualitative permanence. #link("https://github.com/tpicou/Lotka-Volterra/tree/ac2ef5e6490f228841a1032f68b1ef6776b4c3eb/research/counterexample")[Paper, source and verification].

[4] J. Hofbauer and S. J. Schreiber. Permanence via invasion graphs: incorporating community assembly into modern coexistence theory. #emph[Journal of Mathematical Biology] 85 (2022), article 54. #link("https://doi.org/10.1007/s00285-022-01815-2")[Article].

