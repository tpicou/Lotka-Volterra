# A boundary cycle and a proof of permanence

A positive equilibrium tells us that all six species can coexist at one point. **Permanence** requires more. For a fixed realization, every strictly positive start must have a global positive solution. Every such trajectory must eventually stay within the same positive lower and finite upper bounds. **Qualitative permanence** requires this for every realization of the sign pattern that admits a positive equilibrium. The two examples below show how to disprove and prove that statement. Species are numbered 1 through 6 throughout.

## Start with an attracting boundary cycle

In the standalone example, species 6 relays a positive effect from species 2 to species 5. The substitution changes the length of a feedback loop. All three directed simple cycles still have exactly one negative edge, but the graph has no directed triangle. Each of the four proposed five-species obstructions contains a directed triangle. The six-species example therefore passes the cycle test and avoids all four. Its integer matrix has a positive equilibrium. [Matrix, growth vector and equilibrium](../counterexample/PROOF.md)

Now start near the following sequence on the boundary. The digits identify the species present at each equilibrium.

$$
136 \longrightarrow 1346 \longrightarrow 1246 \longrightarrow 1256 \longrightarrow 136.
$$

At the first equilibrium, species 4 has invasion rate $1$. Species 2 and 5 have rates $-5/3$ and $-2$. This identifies the expanding direction. The proof constructs the connecting orbits and shows that the entire cycle attracts an open set containing strictly positive initial states. Along those trajectories $\min_i x_i(t)\to0$. The species attaining the minimum can change as the trajectory visits the four communities. One such trajectory disproves qualitative permanence for this sign pattern. The standard-library Python checker verifies the exact arithmetic, and Lean proves the dynamical conclusion. [Standalone paper](../counterexample/paper.pdf) · [Exact checker](../counterexample/verify.py) · [Lean proof](../counterexample/LEAN.md)

## A positive class with possible boundary cycles

Consider the recipient rows below. The entry in row $i$, column $j$ gives the sign of the effect of species $j$ on species $i$.

```
-000+-
0--000
0+-00+
0+0---
000+-0
+0-++-
```

The canonical support and negative masks are `369c22320:248022000`. The graph passes the cycle condition and avoids all 49 obstructions, so the [Lean classification](../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean) gives its positive verdict. The [680-key theorem](../../Maths/SixSpeciesClassification/Hybrid/Combined680.lean) also covers this key. What follows is another way to understand the result, using a finite test of boundary averages.

Fix arbitrary allowed coefficients $A$ and rates $r$ with a strictly positive equilibrium. The question is whether these equations could sustain a boundary average with every species’ growth nonpositive. Three facts explain why the list to check is finite.

1. **Failure would produce such an average in one recurrent part of the boundary.** Occupation measures are time averages along positive trajectories. If uniform persistence failed, the compactness and return argument would give an invariant probability $\mu$ on a boundary set that is internally chain transitive: its points can return to one another by arbitrarily accurate chains of orbit segments. Integrating $d\log x_i/dt=r_i+(Ax)_i$ along the selected long segments gives $\int (r_i+(Ax)_i)\,d\mu\le0$ for every $i$. The segment lengths are chosen large compared with the initial log abundances, which is essential when initial populations can be very small. [Construction of the measure](proofs/boundary-measures.typ)
2. **A measure on each occupied face has a computable mean.** On a resident set with species $S$, resident growth averages to zero. Thus $r_S+A_{SS}y_S=0$. The positive principal minors of $-A$ give a unique solution. Set the other coordinates of $y^S$ to zero and write $\lambda(S)=r+Ay^S$. Oscillating residents have the same mean growth vector as this face equilibrium. Recurrence gives transient connecting orbits zero mass. If $w_S$ is the mass of each occupied resident set, the test is therefore $\sum_S w_S\lambda_i(S)\le0$ for all six species, with $w_S>0$ on the chosen faces and $\sum_Sw_S=1$. [Resident averaging and recurrence](proofs/boundary-measures.typ)
3. **A recurrent component restricts which faces can carry those masses together.** The face induction puts the endpoints of each genuine boundary connection on feasible resident sets. A newly gained species has strictly positive growth at the source. A species lost has nonpositive growth at the target, including zero. The itinerary scanner enforces these necessary signs and the equations for the same realization. It enumerates candidate cycles; overlapping cycles with compatible signs are joined before testing mixtures. Every actual recurrent collection spanning multiple resident sets is covered in this way. A single resident set already has a positive invader by the principal-minor argument. For this class every surviving candidate cycle uses all six species across its faces, so none lies inside a proper facet. [Face induction](WEAK-GRAPH.md) · [Itinerary scanner](AnchoredItineraries.cs) · [Component and subset enumeration](mixture_elimination.py)

The replay produces four records. A face is encoded by adding $2^{i-1}$ for its resident species $i$. Each row ranges over **every nonempty subset** of the listed faces, allowing zero mass on any other face in that record. Within a subset the positive weights remain arbitrary real numbers.

| Possible faces in a record | Nonempty choices | Choices requiring both solvers |
| --- | ---: | ---: |
| 33, 35, 42, 44, 56 | 31 | 2 |
| 41, 42, 44, 56 | 15 | 1 |
| 24, 25, 33, 35, 42, 44 | 63 | 4 |
| 24, 25, 41, 42, 44 | 31 | 2 |

Here is one exclusion to check by hand. In the first record, species 3 has strictly positive invasion growth on face 33 and on face 42. Any mixture carried by these two faces gives it strictly positive mean growth. A harder choice in that record gives mass to 33, 42, 44 and 56. Species 5 is present only on 56, so its mean lies strictly between zero and its population on 56. The same masses must average every input to every growth row. Also, multiplying a population at two different faces by the same positive interaction magnitude preserves their order. The checker encodes these necessary comparisons, including comparisons of sums of inputs. A real saturated mixture would supply a solution to the encoded inequalities. For all nine choices reaching that stage, Z3 and proof-checking cvc5 both find the inequalities inconsistent. The other 131 choices are excluded by the exact preliminary tests. Together with the written reduction, these checks prove permanence under the positive-equilibrium hypothesis. The nine solver queries are part of this demonstration. The [formal proof](verification-review.md) has its own coverage checks. [Ordered-mixture calculation](ORDERED-MIXTURES.md) · [Query generator](ordered_mixtures.py) · [Class index](lean-coverage.tsv)

## Replay the examples

From the repository root, run the witness arithmetic and look up the positive sign class with

```sh
python research/counterexample/verify.py --details
python research/six-species-classification/classify.py -- '-000+-/0--000/0+-00+/0+0---/000+-0/+0-++-'
```

To regenerate the four records and replay the nine solver queries, use the single-class command in the [ordered-mixture replay instructions](ORDERED-MIXTURES.md#replay-the-reader-guide-class). The [main paper](paper.pdf) states the full classification. The [technical supplement](supplement/supplement.pdf) supplies the detailed proofs, and the [census instructions](census.md) reproduce the enumeration.
