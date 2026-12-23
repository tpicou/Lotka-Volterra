# Claim map for the six-species counterexample

The numbers are the order of the original 40 requests. Each numbered key in [evidence.json](evidence.json) gives the original Lean query output, the matching second-query digest via the common header, the translator signature, the actual checked AnTT statement, dependency and native counts, and the digest of the full statement file. [Definitions](definitions.json) gives exact printed equations with a numbered key and line for statements containing them. The entries marked only by a draft body are internal to proofs or generated code. [Dependencies](dependencies.json) records the direct references for every project declaration and the roots reaching it. [Reach](reach.json) includes transitive library references by count, digest and changed declaration indices. See the [review](review.md) for interpretation and scope.

Source locations refer to [public revision 44297d9](https://github.com/tpicou/Lotka-Volterra/tree/44297d98a44374d6ab80a68d6a82be32d1ecd35e). T denotes [paper.typ](https://github.com/tpicou/Lotka-Volterra/blob/44297d98a44374d6ab80a68d6a82be32d1ecd35e/research/counterexample/paper.typ), P denotes [PROOF.md](https://github.com/tpicou/Lotka-Volterra/blob/44297d98a44374d6ab80a68d6a82be32d1ecd35e/research/counterexample/PROOF.md) and L denotes [LEAN.md](https://github.com/tpicou/Lotka-Volterra/blob/44297d98a44374d6ab80a68d6a82be32d1ecd35e/research/counterexample/LEAN.md). Lean locations use file stems under [Maths/Counterexample](https://github.com/tpicou/Lotka-Volterra/tree/44297d98a44374d6ab80a68d6a82be32d1ecd35e/Maths/Counterexample). Prefix the names with `Maths.Counterexample.` and, for rows 35–40 and S1–S4, also `InvasionGraph.` The common predicates live in `Maths.LotkaVolterra`.

Write X for the six-dimensional closed orthant, Φₜ for `orthantFlow t` and Γ for `cycleSet witnessEdge`. Species 1–6 use Lean coordinates 0–5. Nodes k = 0,1,2,3 are E136, E1346, E1246, E1256 and successors are modulo four. A forward solution is a real-time curve with the coordinate equations imposed at every t ≥ 0 including zero. An entire solution satisfies the equations at every real time. The [review](review.md) spells out the sign, face, topology, permanence and quantifier conventions.

## Main statements and permanence

| Key | Lean declaration and source line | Text | Correspondence after expanding definitions |
|---|---|---|---|
| 01 | `six_species_counterexample` · Counterexample 136 | T30, 46–54, 134–147, 162 · P27, 223 | No inputs. Negative diagonal, both cycle tests, all four exclusions, strictly positive explicit equilibrium, injective nodes, four boundary connections, compact Γ, Φₜ(Γ) = Γ for every t ≥ 0, full asymptotic stability, failure of local permanence for this pair and failure of qualitative permanence for its sign class. The image equality is stronger than row 04. |
| 02 | `open_basin_with_species_approaching_zero` · Counterexample 156 | T30, 147, 153, 162 · P27, 223 · L5 | One open W in X contains Γ and a point with all coordinates positive. Every z in W, including boundary points, has minᵢ Φₜ(z)ᵢ → 0 as t → +∞. No fixed coordinate is asserted to converge to zero. |
| 03 | `witness_cycle_attracts` · Counterexample 101 | T145–147 · L15 | Unconditional attraction uniform on one neighborhood and Lyapunov stability for every forward time, both in X. Rows 32–34 discharge both premises. |
| 04 | `witness_cycle_invariant` · Counterexample 114 | T134–147 · L3 | For each t ≥ 0, every point of Γ maps into Γ. The reverse inclusion uses translations and compactness at Counterexample 121–130. |
| 05 | `permanent_of_common` · Permanence 9 | T48, 162 · L5 | For every real six-by-six A and vector r, common permanence implies the local eventual ε inequalities. The proof chooses δ = min(lo, 1/hi) before any trajectory. |
| 06 | `qualitative_of_common` · Permanence 22 | T48, 162 | For every A, common qualitative permanence implies local qualitative permanence. Apply 05 to each sign-compatible B and r admitting a strictly positive growth zero. |
| 07 | `witness_fails_common_permanence` · Permanence 28 | T162 · L3–5 | Two negations under the common definitions, for the witness with intrinsic r and for its sign pattern. Both follow by contraposition from 01 and 05–06. |

## Exact witness, signs and characteristic weights

| Key | Lean declaration and source line | Text | Correspondence after expanding definitions |
|---|---|---|---|
| 08 | `growth_matrix` · Certificate 30 | T46–53 · P9–24 · L11 | For every real state and every i, growthᵢ = rᵢ + Σⱼ Aᵢⱼ xⱼ. The integer matrix is cast entrywise, j ranges over all six species and the vector field multiplies by xᵢ. |
| 09 | `negative_diagonal` · Certificate 34 | T48, 54 · P27 | Strict negativity of all six integer diagonal entries. This root has the smaller reported axiom sets. |
| 10 | `cycle_product_and_count` · Certificate 127 | T48, 60–63 · P29, 35–42 | For distinct s,u and every fresh tail after [u,s], the product starting at Aᵤₛ and closing back to s is ≤ 0. A negative product forces exactly one negative factor. Empty tail gives length two. Missing edges permit zero. |
| 11 | `interior_equilibrium` · Certificate 147 | T65–67 · P44–49 | The field vanishes at the displayed vector. Positivity and each growth zero are separate lemmas at 141 and 144, used in 01 and its proof. |
| 12 | `cycle_equilibria` · Certificate 163 | T69–77 · P53–71 | The field vanishes at each of the four nodes, including coordinates with nonzero invasion rates and zero population. |
| 13 | `cycle_invasion_rates` · Certificate 159 | T74–79, 139–140 · P73–80 | Equality of the six-entry growth vector at every node with the corresponding row of the rate table. This includes all resident zeros. |
| 14 | `cycle_invasion_sign` · Certificate 170 | T79, 141 · P75–82 | For every k,i, growth is positive iff i is the designated invader, and zero iff the coordinate is strictly positive. Together with the nonnegative nodes this gives strictly negative rates for all other absent species. |
| 15 | `attractionWeight_neg` · Certificate 178 | T143–145 · P209–221 | The weight vector in species order is (−1,−17,−2620,−200,−88,−1). Each entry is strictly negative, including the two restored zero columns. |
| 16 | `characteristic_product` · Certificate 181 | T139–145 · P198–221 | Each six-column row times the negative weights gives respectively 13/3, 1/3, 19, 15. Removing columns 1 and 6 and reversing the weight sign gives the manuscript's Cq. |
| 17 | `characteristicMargin` · Certificate 187 | T143–145 · L15 | Every such six-column product is strictly positive. The direct dynamical proof separately computes the opposite signed transverse rates. |
| 18 | `avoids_motifs` · Certificate 302 | T38, 54, 63 · P42 | For all four motif indices there is no injection of five species into six giving positive product with every nonzero motif entry. Both signs are preserved. Zeros allow additional edges. The triangle proof is at 279–310. |

## Flow and connecting faces

| Key | Lean declaration and source line | Text | Correspondence after expanding definitions |
|---|---|---|---|
| 19 | `global_forward_solution` · GlobalFlow 161 | T83, 162 · L5 | For every z ≥ 0 there exists a forward solution x with x(0) = z. Existence is global in forward time. Bounds use a box depending on z. |
| 20 | `forward_unique` · GlobalFlow 173 | T83, 134 · L5 | Any two forward solutions agreeing at zero agree at every T ≥ 0. No nonnegativity hypothesis is needed for this conditional statement. |
| 21 | `continuous_orthantFlow` · GlobalFlow 231 | T134–147 · L15 | Joint continuity on ℝ × X with time first. The extension evaluates at max(0,t). The semiflow law uses nonnegative times. |
| 22 | `forward_support` · Trajectories 58 | T83 · L5 | For each forward solution, coordinate and t ≥ 0, zero at t iff zero initially, and positive at t iff positive initially. This converts initial relative-interior membership to the all-times hypotheses below. |
| 23 | `face1346_converges` · EasyFaces 128 | T81, 94, 108–110 · P128 | Every forward solution with precisely 1346 positive and all other species zero for every t ≥ 0 tends to node 1, E1346. |
| 24 | `face12346_converges` · EasyFaces 136 | T81, 95, 108–110 · P129 | Under the corresponding all-times hypothesis for 12346, the limit is node 2, E1246. Species 3 disappears. |
| 25 | `face12356_converges` · EasyFaces 144 | T81, 96, 108–110 · P130 | Under that hypothesis for 12356, the limit is node 0, E136. Species 2 and 5 disappear. This is the last connection in cycle order. |
| 26 | `hard_face_species_four_tendsto_zero` · Connections 146 | T114–123 · P134–169 | Every forward solution in the relative interior of 12456 for every t ≥ 0 has coordinate 3 in Lean, species 4, tending to zero. The exponential upper bound is the dependency at line 123. |
| 27 | `hard_face_converges` · Connections 272 | T125–128 · P171–186 | With precisely the same forward and face conditions as 26, the entire state tends to node 3, E1256. No additional boundedness or convergence assumption occurs. |

## Connections and stability

| Key | Lean declaration and source line | Text | Correspondence after expanding definitions |
|---|---|---|---|
| 28 | `entire_cycle_edge` · CompactEdges 243 | T130–135 · P188–192 · L13 | For each k there exists a real-time curve with the vector derivative equal to the field everywhere, lying in the source-plus-invader relative interior at all times, tending to node k at −∞ and node k+1 at +∞. |
| 29 | `first_connection` · Orbit 21 | T137 · L13 | A complete componentwise solution from node 0 to node 1, nonnegative with a zero component at every time. The existential proof uses the explicit sigmoid of Orbit 11. It makes no assertion that the chosen edge in 01 has this particular time origin. |
| 30 | `outgoing_orbits_meet` · BranchUniqueness 264 | T134, 141 · L14 | For k and two complete componentwise solutions with backward limit k, both invader coordinates positive and all other source-absent coordinates identically zero, every time T of the first has some time S of the second with equal states. T precedes S. See the review for the time-shift interpretation. |
| 31 | `first_exit_capture` · ExitCapture 19 | T141 · L14 | Fix k, r > 0 and open W in X. Suppose every entire orthant solution confined to the closed r-ball about k for all t ≤ 0 and on its sphere at zero belongs to W at zero. Then some δ > 0 works for every start strictly within δ and every T ≥ 0 ending on that sphere and staying in the closed ball throughout [0,T]. Its endpoint belongs to W. The statement does not require all starts to exit. |
| 32 | `witness_boundary_attracts` · BoundaryCycle 92 | T141 · P207 · L14 | One open B in X contains Γ. For each open O containing Γ, eventually every boundary start in B is mapped into O, uniformly in those starts. This is the attraction premise in 34. Full stability follows separately. |
| 33 | `witness_is_boundary_cycle` · CycleAttraction 158 | T134–135 · P188–192 | The chosen four entire solutions satisfy the component equations, each has a zero coordinate at each time, and the backward and forward limits are nodes k and k+1 respectively in the orthant. Distinctness is supplied separately in 01. |
| 34 | `witness_attracts_of_boundary` · CycleAttraction 195 | T141–147 · P207–223 · L15 | For any family e satisfying the boundary-cycle and relative-attraction hypotheses for this flow, full stability holds and there is one strictly positive start for which each d > 0 and L ∈ ℝ admit a time t ≥ L and a coordinate below d. The coordinate may depend on t. This implies failure of a uniform lower bound. Row 02 gives the stronger minimum limit on a neighborhood. |

## Supplementary invasion graph

Here K = {1,2,4,5,6}. Bits 0 through 4 of m ∈ Fin 32 denote precisely those species in that order. Species 3 is always absent. Feasibility requires strict positivity on the selected support. The table has zeros off support and vanishing resident growth. The graph concerns possible invasion edges defined by signs, independently of the dynamical connections above.

| Key | Lean declaration and source line | Text | Correspondence after expanding definitions |
|---|---|---|---|
| 35 | `vertex_count` · InvasionGraph 78 | P229–235, 243 · L19 | The list filtering all 32 masks by feasibility has length 18. Distinct feasible supports as vertices also use S1 and S3 or the independent enumeration. |
| 36 | `edge_count` · InvasionGraph 79 | P243 · L19 | The ordered source-first list of all qualifying pairs has length 72. Distinct edges as pairs also use S2 and S3 or the independent enumeration. |
| 37 | `equilibria_iff` · InvasionGraph 131 | P229–235 · L19 | For every real x, nonnegativity, x₃ = 0 and vanishing field jointly hold iff x equals the lifted table point for some feasible mask. Uniqueness on each plane is proved at 110. |
| 38 | `real_edge_iff` · InvasionGraph 197 | P237–243 · L19 | Given both feasible masks, the real and mask predicates agree for the same ordered endpoints. Require distinctness, strictly positive source rates for gains and strictly negative target rates for losses. |
| 39 | `full_face_infeasible` · InvasionGraph 95 | P235 · L19 | Mask 31 is infeasible and its fourth species value is exactly −23/865. This is full support in K only. |
| 40 | `acyclic` · InvasionGraph 92 | P237–243 · L19 | No mask has a nonempty directed path to itself. InvasionGraph 73, 80, 86 give the rank and strict increase on edges and then every nonempty path. |

### Separate verified graph statements

The four results below have a distinct named and all-draft verification. [Supplemental evidence](supplement.json) gives the exact checked statements and their definition matches to the 40-root bundle. The [review](review.md) explains the membership, pairwise inequality and absent-species conventions. The original 40-root count is unchanged.

| Key | Lean declaration and source line | Text | Exact reading |
|---|---|---|---|
| S1 | `vertex_membership` · InvasionGraph 82 | P229–235, 243 · L19 | For each mask m, m belongs to the vertex list iff m is feasible. |
| S2 | `edge_membership` · InvasionGraph 83 | P243 · L19 | For each s,t, the ordered pair (s,t) belongs to the edge list iff Edge s t. No external feasibility premise is needed. |
| S3 | `no_duplicates` · InvasionGraph 84 | P243 · L19 | Both vertex and edge lists have no duplicates. |
| S4 | `absent_rates_nonzero` · InvasionGraph 97 | P235 | For any feasible m and any i other than Lean index 2, if the corresponding bit is false then the rational rate at that point is nonzero. The claim concerns absent species inside K. |
