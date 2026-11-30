import Maths.Counterexample.Attraction
import Maths.Counterexample.BoundaryTransfer
import Maths.Counterexample.GlobalFlow
import Maths.Counterexample.CompactEdges

/-! Transfer of attraction from the boundary to the full nonnegative orthant
for the six-species vector field. The hypotheses on the four connections and
on boundary attraction remain explicit. -/

open Set Filter Function Topology

namespace Maths.Counterexample

abbrev LVPhase := {z : State // ∀ i, 0 ≤ z i}

private instance : LocallyCompactSpace LVPhase :=
  (show IsClosed {z : State | ∀ i, 0 ≤ z i} by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).locallyCompactSpace

noncomputable def nodeInPhase (k : Fin 4) : LVPhase :=
  ⟨cycleNode k, by intro i; fin_cases k <;> fin_cases i <;> norm_num [cycleNode]⟩

/-- Closing the union adds both limit equilibria of each connecting orbit. -/
def cycleSet (edge : Fin 4 → ℝ → LVPhase) : Set LVPhase := closure (⋃ k, range (edge k))

private theorem compact_edge {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] (f : ℝ → E) (hf : Continuous f) {a b : E}
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    IsCompact (closure (range f)) := by
  obtain ⟨A, hA, haA, _⟩ := exists_compact_subset isOpen_univ (mem_univ a)
  obtain ⟨B, hB, hbB, _⟩ := exists_compact_subset isOpen_univ (mem_univ b)
  obtain ⟨l, hl⟩ := eventually_atBot.mp (ha.eventually (isOpen_interior.mem_nhds haA))
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hb.eventually (isOpen_interior.mem_nhds hbB))
  have hK : IsCompact ((A ∪ f '' Icc l r) ∪ B) := (hA.union (isCompact_Icc.image hf)).union hB
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  rintro _ ⟨t, rfl⟩
  by_cases h : t ≤ l
  · exact Or.inl (Or.inl (interior_subset (hl t h)))
  by_cases h' : r ≤ t
  · exact Or.inr (interior_subset (hr t h'))
  exact Or.inl (Or.inr ⟨t, ⟨le_of_not_ge h, le_of_not_ge h'⟩, rfl⟩)

theorem cycle_compact (e : Fin 4 → ℝ → LVPhase) (he : ∀ k, Continuous (e k))
    (hs : ∀ k, Tendsto (e k) atBot (𝓝 (nodeInPhase k)))
    (ht : ∀ k, Tendsto (e k) atTop (𝓝 (nodeInPhase (k+1)))) : IsCompact (cycleSet e) := by
  have hu := isCompact_iUnion fun k => compact_edge _ (he k) (hs k) (ht k)
  exact hu.of_isClosed_subset isClosed_closure
    (closure_minimal (iUnion_mono fun _ => subset_closure) hu.isClosed)

/-- The basin is uniform over its points. The stability clause controls all
forward times after making the initial neighborhood sufficiently small. -/
def AsymptoticallyStable (f : LVPhase → ℝ → LVPhase) (G : Set LVPhase) : Prop :=
  (∃ W : Set LVPhase, IsOpen W ∧ G ⊆ W ∧ ∀ O : Set LVPhase, IsOpen O → G ⊆ O →
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, f x t ∈ O) ∧
  (∀ O : Set LVPhase, IsOpen O → G ⊆ O →
    ∃ V : Set LVPhase, IsOpen V ∧ G ⊆ V ∧ ∀ x ∈ V, ∀ t, 0 ≤ t → f x t ∈ O)

def RelativeBoundaryAttraction (f : LVPhase → ℝ → LVPhase) (G : Set LVPhase) : Prop :=
  ∃ B : Set LVPhase, IsOpen B ∧ G ⊆ B ∧ ∀ O : Set LVPhase, IsOpen O → G ⊆ O →
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ B, (∃ i, x.val i = 0) → f x t ∈ O

private theorem zero_coordinate {x : LVPhase} (h : transverseProduct x.val = 0) :
    ∃ i, x.val i = 0 := by
  by_contra! hn
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hn 3))
    (pow_ne_zero _ (hn 1))) (pow_ne_zero _ (hn 4))) (pow_ne_zero _ (hn 2))) h

/-- The six-dimensional boundary-to-interior step. A genuine forward flow,
four translated heteroclinics in cycle order, and attraction on the boundary
suffice. All open basins and Lyapunov stability in the full space are conclusions. -/
theorem cycle_attracts_of_boundary_attraction
    (f : LVPhase → ℝ → LVPhase) (hf : Continuous (uncurry f)) (f0 : ∀ x, f x 0 = x)
    (fadd : ∀ x a b, 0 ≤ a → 0 ≤ b → f x (a+b) = f (f x a) b)
    (ode : ∀ x t, 0 < t → ∀ i,
      HasDerivAt (fun s => (f x s).val i) (field (f x t).val i) t)
    (e : Fin 4 → ℝ → LVPhase) (he : ∀ k, Continuous (e k))
    (hs : ∀ k, Tendsto (e k) atBot (𝓝 (nodeInPhase k)))
    (ht : ∀ k, Tendsto (e k) atTop (𝓝 (nodeInPhase (k+1))))
    (htranslate : ∀ k a t, 0 ≤ t → f (e k a) t = e k (t+a))
    (hz : ∀ k a, transverseProduct (e k a).val = 0)
    (hb : RelativeBoundaryAttraction f (cycleSet e)) :
    AsymptoticallyStable f (cycleSet e) ∧
      ∃ x : LVPhase, (∀ i, 0 < x.val i) ∧ ∀ d : ℝ, 0 < d → ∀ L : ℝ,
        ∃ t, L ≤ t ∧ ∃ i, (f x t).val i < d := by
  let G := cycleSet e
  let P := fun x : LVPhase => transverseProduct x.val
  have hP : Continuous P := continuous_transverseProduct.comp continuous_subtype_val
  have hG : IsCompact G := cycle_compact e he hs ht
  have hinv (t : ℝ) (ht0 : 0 ≤ t) : MapsTo (fun z => f z t) G G := by
    apply Set.MapsTo.closure _ (hf.comp (continuous_id.prodMk continuous_const))
    rintro y hy
    obtain ⟨k, a, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨k, t+a, (htranslate k a t ht0).symm⟩
  have hzero : ∀ z ∈ G, P z = 0 := by
    apply closure_minimal _ (isClosed_eq hP continuous_const)
    intro y hy
    obtain ⟨k, a, rfl⟩ := mem_iUnion.mp hy
    exact hz k a
  obtain ⟨T, hT, U, hU, hGU, hC⟩ := transverse_contraction_from_connections
    (fun x t => (f x t).val) (continuous_subtype_val.comp hf) (fun k a => (e k a).val)
    e (fun k => k+1) (fun k => continuous_subtype_val.comp (he k))
    (fun k => tendsto_subtype_rng.mp (hs k)) (fun k => tendsto_subtype_rng.mp (ht k))
    (fun k a t h => congrArg Subtype.val (htranslate k a t h))
  let F := fun x => f x T
  have iter (n : ℕ) (x : LVPhase) : F^[n] x = f x ((n:ℝ)*T) := by
    induction n with
    | zero => simp [f0]
    | succ n ih =>
      rw [iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul,
        fadd _ _ _ (mul_nonneg (Nat.cast_nonneg _) hT.le) hT.le]
  obtain ⟨B, hB, hGB, hboundary⟩ := hb
  have sampling : Tendsto (fun n : ℕ => (n:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  obtain ⟨m, hm, W, hW, hGW, hWattr⟩ := boundary_attractor_of_contraction
    (F := F) (hf.comp (continuous_id.prodMk continuous_const)) hG (hinv T hT.le)
    hP (fun z => by
      unfold P transverseProduct
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (z.property 3) _)
        (pow_nonneg (z.property 1) _)) (pow_nonneg (z.property 4) _)) (pow_nonneg (z.property 2) _))
    hzero (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num : -(1/2:ℝ) < 0))
    hU hGU (fun z hzU => by
      simpa [F, P, f0] using hC z hzU (f z 0).property (fun t h => ode z t h.1))
    hB hGB (fun O hO hGO => by
      filter_upwards [sampling.eventually (hboundary O hO hGO)] with n hn
      intro x hx hpx
      rw [iter]
      exact hn x hx (zero_coordinate hpx))
  have hmT : 0 < (m:ℝ)*T := mul_pos (by exact_mod_cast hm) hT
  have hsame : F^[m] = fun x => f x ((m:ℝ)*T) := funext (iter m)
  rw [hsame] at hWattr
  have attr := continuous_time_of_sampled_attraction f hf f0 fadd hG
    (fun x hx t ht0 => hinv t ht0 hx) hmT hWattr
  have hne : G.Nonempty := ⟨e 0 0, subset_closure (mem_iUnion.mpr ⟨0, 0, rfl⟩)⟩
  obtain ⟨x, _, hx, hsmall⟩ := positive_orbit_with_arbitrarily_small_densities
    f hne hGW hW (fun z h => zero_coordinate (hzero z h)) attr
  exact ⟨⟨⟨W, hW, hGW, attr⟩, stable_of_uniform_attraction f hf hG hW hGW
    (fun x hx t ht0 => hinv t ht0 hx) attr⟩, x, hx, hsmall⟩

/-- The edge data required by the paper: a complete orbit on the boundary
from each displayed equilibrium to its cyclic successor. -/
def IsBoundaryCycle (e : Fin 4 → ℝ → LVPhase) : Prop :=
  (∀ k t i, HasDerivAt (fun s => (e k s).val i) (field (e k t).val i) t) ∧
  (∀ k t, ∃ i, (e k t).val i = 0) ∧
  (∀ k, Tendsto (e k) atBot (𝓝 (nodeInPhase k))) ∧
  (∀ k, Tendsto (e k) atTop (𝓝 (nodeInPhase (k+1))))

private noncomputable def edgeState (k : Fin 4) : ℝ → State :=
  Classical.choose (entire_cycle_edge k)

noncomputable def witnessEdge (k : Fin 4) (t : ℝ) : LVPhase :=
  ⟨edgeState k t, fun i => ((Classical.choose_spec (entire_cycle_edge k)).2.1 t i).1⟩

theorem witnessEdge_face (k : Fin 4) (t : ℝ) : SourceFace k (witnessEdge k t).val :=
  (Classical.choose_spec (entire_cycle_edge k)).2.1 t

theorem witness_is_boundary_cycle : IsBoundaryCycle witnessEdge := by
  refine ⟨fun k t => hasDerivAt_pi.mp ((Classical.choose_spec (entire_cycle_edge k)).1 t), ?_,
    fun k => tendsto_subtype_rng.mpr (Classical.choose_spec (entire_cycle_edge k)).2.2.1,
    fun k => tendsto_subtype_rng.mpr (Classical.choose_spec (entire_cycle_edge k)).2.2.2⟩
  intro k t
  have hmissing : ∃ i, exitState k 0 1 i = 0 := by
    fin_cases k
    · exact ⟨1, by norm_num [exitState,cycleNode,invader]⟩
    · exact ⟨4, by norm_num [exitState,cycleNode,invader]⟩
    · exact ⟨2, by norm_num [exitState,cycleNode,invader]⟩
    · exact ⟨3, by norm_num [exitState,cycleNode,invader]⟩
  obtain ⟨i, hi⟩ := hmissing
  have hp := witnessEdge_face k t i
  exact ⟨i, le_antisymm (le_of_not_gt fun h => by simpa [hi] using hp.2.mp h) hp.1⟩

theorem continuous_witnessEdge (k : Fin 4) : Continuous (witnessEdge k) :=
  (continuous_iff_continuousAt.mpr (fun t =>
    (hasDerivAt_pi.mpr (witness_is_boundary_cycle.1 k t)).continuousAt)).subtype_mk _

theorem witness_cycle_compact : IsCompact (cycleSet witnessEdge) :=
  cycle_compact witnessEdge continuous_witnessEdge
    witness_is_boundary_cycle.2.2.1 witness_is_boundary_cycle.2.2.2

theorem witnessEdge_translate (k : Fin 4) (a t : ℝ) (ht : 0 ≤ t) :
    orthantFlow t (witnessEdge k a) = witnessEdge k (t+a) := by
  have h : ForwardSolution (fun s => (witnessEdge k (s+a)).val) := by
    intro s _ i
    simpa [Function.comp_def] using (witness_is_boundary_cycle.1 k (s+a) i).comp s
      ((hasDerivAt_id s).add_const a)
  apply Subtype.ext
  rw [orthantFlow_coe ht]
  exact forward_unique (globalOrbit_spec _).2 h
    (by simpa using (globalOrbit_spec (witnessEdge k a)).1) ht

/-- For the actual global semiflow constructed from the coefficients, boundary
attraction of a boundary cycle implies full asymptotic stability and failure
of the eventual positive species bound for one interior solution. -/
theorem witness_attracts_of_boundary (e : Fin 4 → ℝ → LVPhase) (hedge : IsBoundaryCycle e)
    (hb : RelativeBoundaryAttraction (fun x t => orthantFlow t x) (cycleSet e)) :
    AsymptoticallyStable (fun x t => orthantFlow t x) (cycleSet e) ∧
      ∃ x : LVPhase, (∀ i, 0 < x.val i) ∧ ∀ d : ℝ, 0 < d → ∀ L : ℝ,
        ∃ t, L ≤ t ∧ ∃ i, (orthantFlow t x).val i < d := by
  obtain ⟨ode, hzero, hs, ht⟩ := hedge
  have shift (k : Fin 4) (a : ℝ) : ForwardSolution (fun t => (e k (t+a)).val) := by
    intro t _ i
    simpa [Function.comp_def] using (ode k (t+a) i).comp t ((hasDerivAt_id t).add_const a)
  have translate (k : Fin 4) (a t : ℝ) (ht0 : 0 ≤ t) :
      orthantFlow t (e k a) = e k (t+a) := by
    apply Subtype.ext
    rw [orthantFlow_coe ht0]
    exact forward_unique (globalOrbit_spec _).2 (shift k a)
      (by simpa using (globalOrbit_spec (e k a)).1) ht0
  have resident (k : Fin 4) (a : ℝ) (i : Fin 6) (hi : 0 < cycleNode k i) :
      0 < (e k a).val i := by
    have lim := (continuous_apply i).continuousAt.tendsto.comp (tendsto_subtype_rng.mp (hs k))
    obtain ⟨b, h⟩ := eventually_atBot.mp (lim.eventually (Ioi_mem_nhds hi))
    let s := min b a
    have hp : 0 < (e k s).val i := h s (min_le_left ..)
    have hpos := (forward_support (shift k s) i (sub_nonneg.mpr (min_le_right b a))).2
    simpa [s] using hpos.mpr (by simpa using hp)
  apply cycle_attracts_of_boundary_attraction (fun x t => orthantFlow t x)
    (continuous_orthantFlow.comp continuous_swap)
    orthantFlow_zero (fun x _ _ ha hb' => orthantFlow_add ha hb' x)
    (fun x _ h => hasDerivAt_pi.mp (orthantFlow_deriv h x)) e
    (fun k => (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_pi.mpr (ode k t)).continuousAt).subtype_mk _) hs ht translate _ hb
  intro k a
  obtain ⟨i, hi⟩ := hzero k a
  have h1 := resident k a 0 (by fin_cases k <;> norm_num [cycleNode])
  have h6 := resident k a 5 (by fin_cases k <;> norm_num [cycleNode])
  fin_cases i <;> simp_all [transverseProduct]

end Maths.Counterexample
