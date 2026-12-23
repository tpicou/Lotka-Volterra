# A six-species counterexample to four-motif containment

Can six species satisfy the necessary cycle conditions for qualitative permanence, avoid all four proposed five-species motifs, and still approach extinction from strictly positive initial populations? **Yes.** The integer system in this folder has a strictly positive equilibrium and an asymptotically stable cycle on the boundary. Throughout an open basin containing positive initial states, the least of the six population densities tends to zero. [Paper (PDF)](paper.pdf) · [Written proof and matrix](PROOF.md) · [Lean theorem and verification](LEAN.md)

The [Rattle review](../../verification/rattle/paper-1/) connects 40 named results and four additional invasion-graph lemmas to their original Lean statements. Both AnTT kernels checked each translation. The [claim map](../../verification/rattle/paper-1/claims.md) explains how the results establish the counterexample and which checks concern only the supplement.

## The example

Start with the five-species example of Beldiman and Halanay. Replace the positive interaction from species 2 to species 5 by the path from 2 through 6 to 5. In $\dot x_i=x_i f_i(x)$ the two relevant growth rates are

$$
f_6=1+12x_2-x_6,\qquad f_5=-3+x_6-x_5.
$$

At an equilibrium with species 6 present, substitution gives $f_5=-2+12x_2-x_5$. The subdivision changes the feedback triangle into a four-edge cycle. Every simple directed cycle in the new interaction graph has exactly one negative edge, and the graph has no directed triangle. Each of the four proposed motifs contains one. [Original question, §6](https://arxiv.org/html/2610.38374v3#S6) · [Signed graph and equilibrium](PROOF.md)

The boundary cycle visits the communities $136$, $1346$, $1246$, and $1256$ in order, where each digit labels a resident species. Three connections follow from diagonal Lyapunov estimates. On the fourth face a logarithmic derivative forces species 4 to decay, and the remaining residents converge to the next equilibrium. The four strict characteristic-matrix margins are $13/3,1/3,19,15$. Lean constructs the orbits and proves attraction for the full six-dimensional flow. [Written argument](PROOF.md) · [Formal proof guide](LEAN.md)

## Where it fits in the classification

The complete six-species classification has 49 minimal signed obstructions. This example is the witness `W6`. Its graph realizes motif `M1` through a relay, with species 6 carrying the interaction from 2 to 5. The main classification paper gives the growth equations and the reason for failure. The technical supplement contains the detailed boundary-cycle proof. This folder gives the example, proof and arithmetic checker together for readers interested in the containment question. [Classification and classifier](../six-species-classification/) · [Supplement proof](../six-species-classification/proofs/relay-witness.typ) · [Reader’s guide from this witness to a positive class](../six-species-classification/readers-guide.md)

## Reproduce the calculation

With Python 3.9 or later, run from this folder

```sh
python verify.py --details
```

The script uses the Python standard library and runs on its own. It checks the equilibrium, signed cycles, all 2,880 possible motif injections and the attraction inequalities. The detailed report also lists 18 feasible supports and 72 invasion-graph edges on the face where species 3 is absent. To replay the dynamical proof, use the pinned Lean project in the parent repository. [Exact checker](verify.py) · [Lean instructions](LEAN.md) · [Editable paper](paper.typ) · [Related work](NOVELTY.md)

## Contributions, license and citation

OpenAI’s Astra 6 and Astra 6.2, used through Codex, drove the mathematical investigation, proof development and writing under Theodore J Picou’s direction. Claude Opus 5.5 provided limited input to the project. See the [project licenses and suggested citations](../../README.md#license-and-citation).
