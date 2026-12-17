# Six-species census

The [Lean theorem](../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean) characterizes qualitative permanence for an arbitrary matrix without assuming a count or a complete list of classes. This page describes the separate numerical enumeration.

The census fixes a negative diagonal and allows each off-diagonal entry to be negative, zero or positive. Two patterns belong to the same class when a simultaneous permutation of rows and columns takes one to the other. There are 205,891,132,094,649 labelled patterns and 286,181,094,816 classes.

| Six-species outcome | Labelled patterns | Classes |
|---|---:|---:|
| Violate a cycle condition | 205,839,013,557,862 | 286,108,222,945 |
| Pass both cycle conditions and contain a signed obstruction | 324,011,880 | 451,168 |
| Pass and admit a positive certificate | 51,794,524,907 | 72,420,703 |
| Pass and escape these certificates | 0 | 0 |
| **Total** | **205,891,132,094,649** | **286,181,094,816** |

Every one of the 451,168 cycle-admissible negative classes contains a signed obstruction. The four five-species motifs and 41 initial relay candidates account for 448,402 classes. Removing four redundant relays leaves 37, including W6. Together with the four motifs and eight other six-species entries, this gives the [49 rows covered by the host theorem](obstruction-status.tsv). All 20,303 proper edge subsets of those generators have positive certificates. The independent signed-extension enumeration counts 748 admissible classes containing F2 (538,560 labelled matrices) and 4,346 containing C1 (3,084,480 labelled matrices). Use `python extensions.py --seed F2`, `--seed C1`, or `--seed B1` for overlaps by density. [All 49 signed generators](minimal-obstructions.tsv) · [N1 and N2 representatives](new-obstructions.tsv) · [Fast-species and synchrony examples](new-obstructions-fast.tsv) · [Deletion audit](check_rule.py) · [C1 proof](CLONE-EXTENSIONS.md) · [B1 proof](check_terminal.py)

The [680-key index](lean-coverage.tsv) concerns a subset of the positive cases. A [single theorem](../../Maths/SixSpeciesClassification/Hybrid/Combined680.lean) proves these are 680 distinct permanent sign classes, with additional family results indexed for 36. The 8,481 intervals in the [Lean proof map](verification-review.md) count placements and exclusions, which may overlap.

The written census argument uses the five-species classification to settle every reducible case. At size five, all 211,555 admissible classes avoiding the four published motifs have positive certificates, and the remaining 603 contain an obstruction. [Five-species proof and Schur transfer](PIVOT-CERTIFICATES.md) · [Component tests](POSITIVE.md) · [Invasion graph theorem](WEAK-GRAPH.md) · [Resident-prefix theorem](HYBRID.md)

## Files and reproduction

The frontier contains zero classes at every interaction count. Generate `strong.tsv` with the census option `--strong strong.tsv` and run `python unresolved.py strong.tsv` to reproduce the empty list and check the labelled totals at each density. [Frontier](unresolved-6.tsv) · [Extractor](unresolved.py) · [Arc table](census-edges.tsv)

The independent signed-extension enumeration finds 149 admissible classes containing B1 (107,280 labelled matrices). Of these, 143 also contain another listed obstruction. [Signed-extension enumeration](extensions.py) · [Witness data](terminal-witnesses.json)

From this folder, run the following in Windows PowerShell. The C# source uses the standard library and works with the .NET Framework C# 5 compiler. The executable is written to the temporary directory. The comparison prints differences, if any.

~~~powershell
$exe = Join-Path $env:TEMP 'lv-six-census.exe'
& "$env:WINDIR\Microsoft.NET\Framework64\v4.0.30319\csc.exe" /nologo /optimize+ "/out:$exe" census.cs Sequential.cs AnchoredItineraries.cs
Compare-Object (Get-Content census.tsv) (& $exe)
py -3 census_check.py
~~~

With Mono, run the equivalent commands below.

~~~sh
mcs -optimize+ -out:/tmp/lv-six-census.exe census.cs Sequential.cs AnchoredItineraries.cs
mono /tmp/lv-six-census.exe > /tmp/lv-six-census.tsv
diff --strip-trailing-cr census.tsv /tmp/lv-six-census.tsv
python3 census_check.py
~~~

The executable accepts a final size from 1 to 6, with 6 as the default. Set `--relays PATH` to read the relay-pattern JSON from another working directory. Add `--strong FILE` to export one signed representative for every strongly connected class through the chosen size. In that export, bit `6*i+j` in `support_hex` means an arc from vertex `i` to vertex `j`, using zero-based labels. The same bit in `negative_hex` marks a negative coefficient. The matrix entry is in row `j`, column `i`. For dimension six the export contains 1,150,979 representatives. Its row order can depend on the runtime's hash-set iteration order.

Add `--edges FILE` to reproduce [census-edges.tsv](census-edges.tsv) for the final dimension. It includes the unrestricted numbers at each arc count. For a vertex permutation, an orbit of ordered pairs of size $k$ contributes $1+2z^k$ to the generating polynomial for all fixed signed patterns. The coefficient of $z^m$ in the product counts the fixed patterns with $m$ arcs. The accompanying positive, obstruction and unresolved columns count only cycle-admissible patterns.

Across the **705,854,646** classes with at most twelve arcs, **32,399,106** are qualitatively permanent, **117,989** pass the cycle condition and contain an obstruction, and **673,337,551** violate the cycle condition. This gives a complete dynamical classification through twelve interactions. [Final sparse proofs](TWELVE-COMPLETE.md)

[census.tsv](census.tsv) tabulates dimensions one through six. A one in `long_cycle` means the support contains a directed simple cycle of length at least three. The certificate mask is a sum of the following bits.

| Bit value | Meaning |
|---:|---|
| 1 | Contains at least one of the four published motifs |
| 2 | Contains the [standalone six-species relay witness W6](../counterexample/) |
| 4 | Contains at least one of the 41 relay patterns |
| 8 | Every strongly connected component passes a positive test |
| 16 | Contains at least one of the independently constructed six-species obstructions in `new-obstructions.tsv` |
| 32 | Contains T1, T2, F1, F2 or C1 from `new-obstructions-fast.tsv`, or B1 from `terminal-obstructions.tsv` |
| 64 | A strongly connected six-species graph has a realizable nonpermanent synchrony quotient |
| 0 | No test gives a verdict |

## Why the enumeration is exhaustive

1. **Generate unsigned supports.** Starting with the empty graph, append a vertex to a representative of every smaller support and choose its incoming and outgoing neighborhoods independently. Keep a candidate if the appended vertex maximizes the lexicographic triple of out-degree, in-degree and number of reciprocal neighbors. Every graph has such a vertex. Removing it yields a graph in the previous list, so this filter retains a representative of every orbit. Sort vertices by their triples, range over all permutations within ties and keep the lexicographically canonical encoding (the least integer in the chosen bit encoding). The resulting numbers of distinct unsigned supports are 1, 3, 16, 218, 9,608 and 1,540,944.
2. **Assign cycle signs.** Each nonzero directed simple cycle must contain exactly one negative edge. List all cycles by choosing their smallest vertex as the start and traversing each possible order of their other vertices. For each cycle, keep its already chosen negative edge or branch on each choice of its first negative edge. Fix every other edge in that cycle positive. A choice contradicting earlier signs terminates that branch. Completed branches are in bijection with admissible signings of the edges on cycles.
3. **Count free signs.** An arc lies on a directed cycle if and only if its endpoints lie in the same strongly connected component. The remaining arcs can carry either sign independently. Each obstruction is strongly connected, and the positive tests depend only on signs internal to components. Thus the free signs preserve all table entries.
4. **Count labelings and orbits.** Let `G` have automorphism group `H`, and let `f` be the number of free arcs. Each admissible internal signing contributes `(n! / |H|) 2^f` labelled patterns. For each `h` in `H` preserving this signing, the free signs fixed by `h` can be assigned independently on the `c(h)` orbits of free arcs. Summing `2^c(h)` over all such pairs of a signing and a permutation and dividing by `|H|` gives the orbit count by Burnside's lemma. The program checks divisibility in every cell and rejects an overlap between positive and negative certificates.
5. **Compute the unrestricted total.** An arbitrary pattern is fixed by a vertex permutation exactly when its ternary entries are constant on each orbit of ordered pairs of distinct vertices. If the permutation has `b` such orbits, it fixes `3^b` patterns. Average over the 720 permutations to obtain 286,181,094,816.

Large signed families are indexed by their possible signs in the first nine arc positions and checked against each remaining full graph. This index only filters candidates. The exact containment test uses every signed arc. Exact six-species positive inputs are indexed on canonical unsigned supports. The primary scan also checks every previously uncertified or negatively classified strong-six representative with the bounded anchored search, and rejects a positive/negative overlap. Its visit limit is 25,000. The search always sees the lexicographically minimal negative mask on the canonical unsigned support, making this bounded verdict invariant under relabelling. The program can check these independent representatives concurrently. Use `--workers 1` for a serial run. [Anchored search](AnchoredItineraries.cs) · [Solver table inventory](certificate-tables.txt)

When an update adds six-species proofs, `census_update.cs` can apply them to an existing verified strong export. Compile it alongside the three census sources and select `CensusUpdate` as the entry point. The seven arguments are the old strong export, old census, old arc table, certificate directory, new strong export, new census and new arc table. The updater recomputes unrestricted signed containment, the synchrony quotient test and the catalogue lookups at each strong-six representative. It checks every labelled orbit weight \(6!/|\mathrm{Aut}|\), the previous class and labelled counts for each certificate mask, and the previous unresolved totals at each arc count. It rejects overlaps of positive and negative certificates and preserves earlier proofs. Running the primary census reproduces the same tables from unsigned supports. [Incremental checker](census_update.cs) · [Canonical catalogue inventory](canonical-tables.txt)

The certificate catalogue includes deletion-minimal examples, optional-interaction families and the B01 family. For example, B01 covers 24 classes and 17,280 labelled patterns. [Deletion-minimal certificates](continuation/minima-2026-11-29/README.md) · [H02, H03 and H11](continuation/frontier-2026-11-29/README.md) · [B01 census audit](continuation/b01-verification-2026-11-29/census.json)

## Independent checks

[census_check.py](census_check.py) directly enumerates every ternary labelled matrix through dimension four, counts its automorphisms and compares every cell. It also reconstructs every labelled cell through six from its counts of strongly connected blocks. For fixed labelled blocks of sizes `s_i`, let `D` be the number of allowed acyclic interconnections. Inclusion–exclusion over nonempty sets `S` of blocks required to be sources gives

$$
D(B)=\sum_{\emptyset\ne S\subseteq B}(-1)^{|S|+1}
3^{(\sum_{i\in S}s_i)(\sum_{j\in B\setminus S}s_j)}D(B\setminus S),
\qquad D(\emptyset)=1 .
$$

The power of three accounts for all directed signed choices from source blocks to the other blocks, including missing arcs. The checker ranges over set partitions of the labelled species, multiplies the counts for their blocks, and combines these independent choices with `D`. This test checks the treatment of all reducible graphs at size six. Its dimension-six strongly connected counts are inputs to that particular check.

[census_cycle_check.cs](census_cycle_check.cs) independently computes the cycle-admissible counts for **both labelled matrices and isomorphism classes**. Compile this single source as a separate executable with the same compiler. From dimension one through six its labelled totals are 1, 7, 265, 42,433, 25,048,041 and 52,118,536,787. Its class totals are 1, 4, 48, 1,837, 212,158 and 72,871,871.

This second count uses the fact that positive arcs form a DAG. Fix a topological ordering of the positive subgraph, so every backward arc is negative. For each of the 32,768 possible supports of forward arcs, first enumerate the simple cycles whose forward arcs lie in this support. A cycle with at least two backward arcs forbids those backward arcs from occurring together. A cycle with one backward arc forbids that arc if any forward edge of its path is assigned negative. A subset sum over the allowable sets of backward arcs counts their completions for each choice of forward signs. If a labelled graph has `L` topological orders of its positive subgraph, it occurs for exactly `L` of the `n!` choices of order. Weighting the fixed-order counts by `n!/L` yields the labelled total.

For the class count, fix a permutation of the vertices and partition them into its orbits. Within one orbit a nonzero arc and its permuted images would form a monochromatic directed cycle, so all such arcs are absent. Between orbits, the positive quotient graph is acyclic. Indeed, a directed cycle in the quotient can be lifted to a path from some vertex to a permuted copy of that vertex, and repetitions of the corresponding permutation close the path into a positive walk. Apply the same forward/backward counting argument to each topological order of the vertex orbits, assigning each orbit of arcs a common sign. Check cycles on the original vertex set, counting two backward steps even if both belong to the same arc orbit. Correct for the number of quotient topological orders, then average the fixed counts over the permutation cycle types. This computation uses neither unsigned-support isomorphism nor the strong-component tables.

At size five, 603 classes contain one of the four original motifs. This agrees with the reported difference between 630 candidate patterns and the 27 that avoid all four. [Beldiman and Halanay, Section 6](https://arxiv.org/html/2610.38374v3#S6)

The dense five-species solver sweep took the 4,970 previously unresolved strong representatives with at least nine nonzero off-diagonal coefficients after the sequential tests. One labelled normalization with the `linear1_strict` encoding yielded 2,559 double-UNSAT results. Reversing the five labels for the other 2,411 yielded 472 more. The [3,031 input patterns](invasion-dense-five.tsv) record the successful labelling so each query can be regenerated directly. For every row, Z3 and cvc5 both returned UNSAT. The cvc5 run used its `check-proofs` option. The sign proofs and the other solver sweeps are counted by union in the census. [Encoding and replay](INVASION-SMT.md)

At size six, 10,708 classes contain the preceding six-species example, of which 3,053 avoid the four original motifs. The 41 relays cover 59,148 classes avoiding those four. The previous example and the relay count overlap, as recorded by the mask in each row.
