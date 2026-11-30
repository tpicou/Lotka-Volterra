# Persistence from a resident prefix and a restricted invasion graph

Let \(A\) have negative diagonal, \(-A\) a P-matrix, a strictly positive equilibrium, and a compact absorbing set for the nonnegative flow. Write \(\lambda_i(S)\) for the invasion rate at the unique equilibrium on a feasible support \(S\). Form the strict-gain graph of the companion proof. Its edges require positive rates for gained species and nonpositive rates for lost species. [Strict-gain graph and the face induction](WEAK-GRAPH.md)

**Theorem.** Start with the empty set \(U\). Adjoin a species \(i\) whenever every feasible equilibrium with support \(S\supseteq U\) omitting \(i\) has \(\lambda_i(S)>0\). Stop when no such \(i\) remains. If the strict-gain graph on **proper feasible supports containing the resulting \(U\)** is acyclic, the full realization is permanent.

The single-species average-growth argument gives, after each adjoining step, a compact forward invariant set absorbing all positive trajectories on which the coordinates in \(U\) are uniformly positive. This works because each ergodic invariant measure on the set with \(x_i=0\) has mean equal to the equilibrium on its resident support. The invariant-measure test for the next coordinate is therefore strictly positive. There are finitely many steps. [Single-species argument and compact absorbing sets](POSITIVE.md)

For clarity, the face induction for the remaining step can be performed inside the last absorbing set \(X\). Take the compact attractor of the restricted semiflow on \(X\). Every complete orbit on it has resident support containing \(U\). Intersect each coordinate face with this attractor. The intersections are compact and invariant, so the induction through proper faces and the ordering of their boundary Morse sets apply verbatim with just the supports that occur. More explicitly, on a feasible face \(I\supseteq U\) each proper resident boundary support \(S\subsetneq I\) admits a strictly positive invader from \(I\setminus S\) by P-matrix complementarity. This invader belongs to \(I\setminus U\). The boundary growth test in this face uses those remaining coordinates and treats the uniformly positive coordinates as auxiliary variables. It yields the compact resident attractor in the relative interior whenever that relative interior is represented. If \(I=U\), the entire face intersection is already compact in its relative interior. For an infeasible face the strictly increasing resident-log combination from the companion proof still rules out recurrent visits to an interior compact set. Isolation at zero rates and the endpoint inequalities use only the coordinate equations along complete orbits, so are valid relative to this attractor. Empty face intersections contribute no Morse set. The acyclic order on the remaining proper supports now supplies the boundary Morse decomposition on the full face. The same positive-invader argument gives uniform persistence of the remaining coordinates, and \(X\) absorbs every positive orbit. If all coordinates were adjoined, persistence already holds. [Induction and isolation proof](WEAK-GRAPH.md) · [Patel and Schreiber, Theorem 1](https://doi.org/10.1007/s00285-017-1187-5)

For a five-species component with one upstream species, the upstream logistic coordinate is constant on the compact attractor of its positive absorbing region. Apply the argument there with that coordinate as an auxiliary variable. For a downstream singleton, ordinary permanence of the five-species block suffices by the following quantitative estimate.

## A downstream singleton driven by an oscillating persistent block

Let an autonomous resident block obey \(\dot x=\operatorname{diag}(x)A(x-z)\), with \(A\) nonsingular, and let
\[
 \dot y=y\big[c(x-z)+b(a-y)\big],\qquad a,b>0 .
\]
Here \(c\) is a row vector and \(a\) is the compatible positive downstream equilibrium coordinate. Suppose each resident coordinate eventually lies in \([l,u]\) with \(0<l\le u\); the same box is allowed for all trajectories. Put \(w=cA^{-1}\), \(M=\sum_i |w_i|\max(|\log l|,|\log u|)\), and \(p=\exp(\sum_i w_i\log x_i)\). The linear identity \(wA=c\) gives \((\log p)'=c(x-z)\). Thus \(v=p/y\) satisfies the forced scalar linear equation \(v'=bp-bav\). Eventually \(e^{-M}\le p\le e^M\). Comparison with the two constant forcing terms gives, for every positive downstream solution, the eventual bounds
\[
 \frac{a}{2}e^{-2M}<y(t)<2a e^{2M}.
\]
The two constants are independent of the trajectory. The reciprocal of \(y\) solves a scalar linear equation with continuous coefficients, so every global positive core solution lifts from any positive downstream initial value. On finite intervals positivity and finiteness follow from the integrating factor formula. Projection of full trajectories gives the converse. Hence the coupled realization is permanent if and only if its autonomous resident realization is permanent. This argument allows any uniform oscillation inside the resident box. Lean proves the displayed estimate, including existence of the row weights from nonsingularity, in arbitrary finite dimension. [Downstream Lean theorem](../../Maths/LotkaVolterraSix/Downstream.lean)

## Finite query

Failure of the theorem's sufficient condition produces one subset \(U\) with both properties below.

1. Some directed strict-gain cycle consists entirely of proper feasible supports containing \(U\).
2. For each \(i\notin U\), some feasible \(S\supseteq U\), \(i\notin S\), has \(\lambda_i(S)\le0\).

The algorithm asks for any such subset and ambient coefficients simultaneously. Omitting a reachability condition on \(U\) is valid because failure produces the actual terminal subset. Nonpositive blockers include equality. The empty support is eligible as a blocker whenever \(U\) is empty. Cycle vertices use the established nonempty-support encoding. `hybrid0q_strict` adds these conditions and the one-coordinate pivot sign implications to the relaxed linear bordered-minor equations. Those pivot implications are weak where optional coefficients may vanish. An unsatisfiable query proves universal permanence. The `subpatterns` mode simultaneously covers all deletions of off-diagonal coefficients, including reductions that split the strong component. [Query generator](invasion_hybrid.py) · [Linear equations and normalization](INVASION-SMT.md)
