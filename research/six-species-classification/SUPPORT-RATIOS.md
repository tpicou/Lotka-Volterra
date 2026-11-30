# Lower bounds on abundance ratios

An observed species can force another species to be present on the boundary of the region reached by positive trajectories. The following test applies to different interaction profiles as well as to shared drivers.

Fix a compact forward-invariant set absorbing every positive trajectory. Let \(f_i=r_i+(Ax)_i\) be a per-capita rate. Fix a species \(i\), a set \(J\) of other species and positive weights \(p_j\). Suppose every feasible support \(S\) of an ergodic invariant measure on this set with \(i\notin S\) satisfies
\[
\lambda_i(S)-\sum_{j\in J}p_j\lambda_j(S)>0.
\]
Resident rates in this formula are zero. Then there is a constant \(c>0\), uniform in the positive initial state, such that eventually
\[
 x_i(t)\ ≥\ c\prod_{j\in J}x_j(t)^{p_j}.
\]
In particular, every point in the closure of this eventual region with all of \(J\) present also has \(i\) present. An empty \(J\) gives ordinary persistence of \(i\).

**Proof.** Write \(h=f_i-\sum p_j f_j\). Each ergodic measure on the compact invariant face \(x_i=0\) gives \(h\) the mean in the hypothesis, by the resident mean identity. Only finitely many such means occur. Ergodic decomposition therefore gives a common positive lower bound for all invariant probability means on this face. If the face is empty, compactness already bounds \(x_i\) away from zero. Otherwise there are a fixed \(T>0\), \(a>0\), and a neighbourhood of the face on which \(\int_0^T h(x(t))\,dt>a\). Indeed, failure for arbitrarily large times on the face would give an invariant empirical-measure limit with nonpositive mean. Continuity extends the strict bound to a neighbourhood.

On positive orbits write \(R=x_i/\prod x_j^{p_j}\). The other densities are bounded above, so \(R\le c_0\) implies that the starting point belongs to the neighbourhood, for a common \(c_0>0\). The logarithmic derivative of \(R\) is \(h\). Below \(c_0\) the ratio therefore grows by a factor at least \(e^a\) at the next time step of length \(T\). From any higher level the ratio can fall by a factor at most \(e^{T\max |h|}\) in that step. After finitely many steps the ratio stays above \(c_0 e^{-T\max|h|}\) at step times, hence above \(c_0 e^{-2T\max |h|}\) at intermediate times. The points satisfying the resulting weak inequality for all future times form a closed forward-invariant absorbing subset. This last description uses the undivided inequality, which is continuous on coordinate faces.

The continuous-time bound improves to \(c_0 e^{-MT}\), where \(h\ge -M\) on the absorbing set. Write \(L=\log R\) and \(C=\log c_0\). For any offset \(0\le s\le T\), induction gives
\[
 L(s+nT)\ge\min\{C-MT,\; L(s)+na\}.
\]
Above \(C\) the next endpoint is at least \(C-MT\). Below or at \(C\), its gain is at least \(a\). Since \(L(s)\ge L(0)-MT\) for every offset, a single integer \(n\) suffices for all offsets on that orbit. Lean proves this continuous bound, its expression as an undivided product of real powers, and the support implication at every limit point. The fixed-window integral premise is supplied by the compact invariant-measure argument above. [Lean proof](../../Maths/SixSpeciesClassification/SupportRatios.lean)

**Finite iteration.** Begin on the absorbing set for any already certified resident prefix. Keep an outer list of feasible proper supports. Whenever the criterion applies and removes at least one member, discard all supports containing \(J\) but omitting \(i\), and restrict to the smaller absorbing set from the proof. The process stops after finitely many deletions. An acyclic invasion graph on the remaining supports proves permanence by the relative face argument. [Relative face argument](HYBRID.md)

The arithmetic query marks a candidate cycle and chooses a list of feasible supports including its vertices. If any kept support contains \(J\) but omits \(i\), at least one kept support without \(i\) must violate the strict rate test for each proposed weighting. The terminal list above has this property. An unsatisfiable formula therefore certifies permanence. The comparisons multiply all rates at one support by the same positive principal denominator. A positive row normalization multiplying rates by factors \(d_i\) changes each tested original weight to \(p_jd_j/d_i\), which remains positive. Thus the normalization preserves this sufficient criterion. Each included family uses its recorded weighting options and permits exactly the coefficient deletions specified by the manifest. [Query generator](invasion_ratios.py)
