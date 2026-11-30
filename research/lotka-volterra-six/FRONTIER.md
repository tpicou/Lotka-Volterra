# Maximal signed templates avoiding the obstructions

There are **84** maximal strong five-species sign patterns and **624** in six species avoiding the obstructions that transfer to arbitrary signed superpatterns. Every strongly connected pattern avoiding those generators is a signed subpattern of one of the templates of the same size. Maximality and containment refer to nonzero off-diagonal signs, up to simultaneous row and column permutation. The diagonal is always negative. The four-motif-plus-relay list gave 617 maximal six-species templates, N1 and N2 gave 609, T1, T2 and F1 gave 618, F2 gave 632, C1 gave 626, and B1 gave 624. The `--relay-baseline` switch reproduces the first count. Forbidding a template can expose several previous subtemplates as new maxima.

[Five-species templates](maximal-5.txt) · [Six-species templates](maximal-6.txt) · [Regenerator](frontier.cs)

## Completed frontier

All 680 original classes have positive certificates. The final B01 replay settles 24 classes across 17,280 labelled patterns. The regenerated frontier, its deletion minima and its cover by maximal templates are all empty. [B01 verification](continuation/b01-verification-2026-11-29/README.md) · [Classes](unresolved-6.tsv) · [Minimal classes](minimal-unresolved-6.tsv) · [Host cover](frontier-cover.tsv)

Across the 680 classes in the original frontier, a realization admitting a positive equilibrium and any invariant affine hyperplane through the positive orthant is permanent, including for starts away from that plane. Such a plane can only express proportionality between two species. This covers suitable coefficients in 133 patterns. Every proper invariant set defined by linear constraints on the log abundances also has permanent dynamics on that set. [Proofs and exact scope](CLONES.md) · [Exhaustive quotient and certificate checks](check_affine_lifts.py)

An exhaustive rule requires a proof for each remaining class. After each new proof, recompute the census, check the signed representatives and the labelled orbit counts, and test the public classifier on relabellings.

## Proof of the covering property

Fix the dimension. The collection consists of all strongly connected, cycle-admissible signed graphs avoiding the four published obstructions and, in six species, the relays and the generators in the six-species obstruction tables. C1 has its own matched-coefficient proof for arbitrary signed superpatterns. If a member is contained in a larger member, add one of the larger graph's extra signed arcs. The smaller graph stays strongly connected, and every cycle or unrestricted obstruction embedding of the intermediate graph would also occur in the larger graph. Thus it suffices to check extensions by one arc. [Five-saddle generators](new-obstructions.tsv) · [Additional generators](new-obstructions-fast.tsv) · [C1 proof](CLONE-EXTENSIONS.md) · [Terminal obstruction](terminal-obstructions.tsv)

Starting with the complete strongly connected export, the program discards the obstruction classes, then deletes each single arc from every remaining member. Deletions known to destroy strong connectivity by removing the last input or output of a vertex can be skipped. It canonicalizes by sorting signed in/out-degree signatures and minimizing a base-four encoding over permutations within tied groups. A marked graph that belongs to the original collection has a strictly larger admissible, obstruction-free host. Every nonmaximal member is marked by the preceding argument. Sorting and printing the unmarked representatives gives the two lists.

## How templates were used in the search

A certificate allowing each off-diagonal coefficient to carry its indicated sign or vanish covers all signed subpatterns of that template. The five-species classification is complete. At six species, positive proofs on maximal templates and their signed edge deletions cover families simultaneously. The search ranks a candidate by sampling its strong subpatterns and estimating how many currently lack a certificate. Sampling affects the order of solver calls only. Each family entered in the census has a successful deterministic certificate. [Closed-family proofs](invasion-cover.tsv) · [Branch candidate generation](cover_candidates.cs) · [Five-species theorem](PIVOT-CERTIFICATES.md)

The maximal counts are combinatorial. The paper's positive and negative totals use only certificates actually proved.

## Reproduce

Run the census with `--strong strong.tsv` as described in [the census instructions](census.md), then run these commands in this directory. The output is one slash-separated matrix per line, with recipient rows.

~~~sh
mcs -optimize+ -out:/tmp/lv-frontier.exe frontier.cs
mono /tmp/lv-frontier.exe strong.tsv 5 > /tmp/maximal-5.txt
mono /tmp/lv-frontier.exe strong.tsv 6 > /tmp/maximal-6.txt
~~~

The program emits each pattern in its own canonical labelling, so changing the order of the census export preserves the sorted output.

To generate candidate deletions, compile `cover_candidates.cs` together with `frontier.cs` and select `Cover` as the main class. Run `Cover strong.tsv maximal-6.txt 20` to rank all distinct one-arc deletions that have sampled unresolved descendants. The final argument controls the number of samples at each arc count for ranking. Passing those output rows instead of `maximal-6.txt` generates the next layer. For the actual proof, use `check_invasion.py --table invasion-cover.tsv --cvc5 --z3 PATH` to replay the retained certified families. The published counts use exact containment and do not use sampling weights.

Use `Cover --exact strong.tsv maximal-6.txt` to count the distinct unresolved classes contained in each listed host. The switch `--exact-children` counts them for each distinct one-edge deletion instead. Both use all permutations and count a contained class once for each host that contains it.

## A historical five-support test at sixteen interactions

Consider the pattern \(\mathtt{6c78d9310:205000300}\) with intrinsic growth positive exactly for species \(0,2,3\). The companion data contain an integer realization of the invasion-graph cycle \(14\to44\to60\to57\to19\to22\to14\). A support label is a bit mask, with species \(i\) represented by \(2^i\). The sum of the six invasion rates is positive at each of its 27 feasible proper supports. On the active set \(14,19,22,44,57\), exact enumeration of the 922 oriented cofactor choices yields respectively \(0,0,0,4,10\) separating choices of orders one through five. In particular, a test restricted to order three misses this permanent realization's five-support mixture. [Control data](sixteen-cycle-controls.json) · [Exact replay](check_portfolio_paths.py)

Write \(\lambda_i(S)\) for species \(i\)'s growth at the equilibrium on support \(S\). At the earlier exploration checkpoint, the unresolved inequality on this branch was
\[
 \lambda_1(57)\lambda_0(44)\lambda_3(22)\lambda_2(19)
 \ \ge\
 [-\lambda_2(57)][-\lambda_1(44)][-\lambda_0(22)][-\lambda_3(19)].
\]
To see what it would prove, set \(a=\lambda_2(19)>0,\ b=-\lambda_3(19)\ge0,\ u=-\lambda_0(22)\ge0,\ v=\lambda_3(22)>0,\ w=\lambda_0(44)>0,\ x=-\lambda_1(44)\ge0\). On this branch \(\lambda_0(14)>0,\ \lambda_1(57)>0,\ \lambda_2(57)\le0\). The nonnegative weights \((vxa,vwa,bux,uxa,0,0)\) give zero weighted growth on \(19,22,44\). On \(57\) their weighted growth equals the difference between the two sides. If \(x>0\), weighted growth on \(14\) is strictly positive. If \(x=0\), weighted growth on \(57\) is strictly positive. A proof of the inequality for all coefficients on this branch would therefore exclude a componentwise nonpositive average assigning positive mass to all five supports. The four-input theorem and complete replay now settle this pattern across all branches. The displayed experiment remains a useful example of why low-order tests alone were insufficient; it is no longer an open-class claim.

Before the B01 closure the extension check identified permanent hosts containing an undecided minimum. Its final replay confirms an empty family of minima and exceptions. [One-arc extension checker](extension_boundary.py) · [Exception register](positive-superpattern-exceptions.tsv)
