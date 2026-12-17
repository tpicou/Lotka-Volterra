import Maths.LotkaVolterraRelayReduction.CertifiedAttractor

namespace Maths.LotkaVolterraRelayReduction.CertifiedCycle.Geometry
open Set Filter Topology Function CertifiedFace RelayChain.BoxFlow Maths.Counterexample
noncomputable section
variable {n m k : ℕ} [NeZero n] [NeZero k] {C : Packet n m k} {G : Geometry n k}

/-- An open set in the ordinary Euclidean population coordinates. Every
initial state is strictly positive and inside the box. Uniform attraction
also holds for arbitrary classical solutions with these initial values. -/
def PositiveBasin (M : Model (G.ambient C).field (G.ambient C).upper) (cycle : Set (Space C G)) : Prop :=
  ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧
    (∀ z ∈ V, ∀ i, 0 < z i ∧ z i < (G.ambient C).upper i) ∧
    (∀ O : Set (Space C G), IsOpen O → cycle ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ w : Space C G, w.val ∈ V → M.flow t w ∈ O) ∧
    (∀ w : Space C G, w.val ∈ V → ∀ x : ℝ → (Fin n → ℝ),
      RelayChain.BoxFlow.ForwardSolution (G.ambient C).field x → x 0 = w.val →
      ∀ t ≥ 0, x t = (M.flow t w).val)

omit [NeZero k] in
private theorem positive {M : Model (G.ambient C).field (G.ambient C).upper} {cycle : Set (Space C G)}
    (geo : G.Valid C) (nonempty : cycle.Nonempty)
    (stable : CharacteristicAttraction.CycleStable (fun z t => M.flow t z) cycle) : PositiveBasin M cycle := by
  obtain ⟨W,hw,inc,attract⟩ := stable.1
  obtain ⟨W₀,op,eq⟩ := isOpen_induced_iff.mp hw
  let U := (G.ambient C).upper
  let P := {z : Fin n → ℝ | ∀ i, 0 < z i ∧ z i < U i}
  have openP : IsOpen P := by
    dsimp [P]; simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  obtain ⟨z,hz⟩ := nonempty
  have zw : z.val ∈ W₀ := by change z ∈ Subtype.val ⁻¹' W₀; rw [eq]; exact inc hz
  let y := fun (s : ℝ) (i : Fin n) => (1-s)*z.val i + s*(U i/2)
  have yc : Continuous y := by apply continuous_pi; intro i; dsimp [y]; fun_prop
  have yz : y 0 = z.val := by funext i; simp [y]
  obtain ⟨r,rp,inside⟩ := Metric.isOpen_iff.mp (op.preimage yc) 0 (show y 0 ∈ W₀ by rw [yz]; exact zw)
  let s := min (r/2) (1/2)
  have sp : 0 < s := lt_min (half_pos rp) (by norm_num)
  have sr : s < r := (min_le_left ..).trans_lt (half_lt_self rp)
  have one : 0 ≤ 1-s := by dsimp [s]; linarith [min_le_right (r/2) (1/2:ℝ)]
  have inner (i : Fin n) : 0 < y s i ∧ y s i < U i := by
    have up : 0 < U i := by change 0 < ((G.ambient C).cap i : ℝ); exact_mod_cast (geo.1 i).1
    have b := mul_nonneg one (sub_nonneg.mpr (z.property.2 i))
    have c := mul_pos sp (half_pos up)
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg one (z.property.1 i)) c,by dsimp [y]; nlinarith only [b,c]⟩
  refine ⟨W₀ ∩ P,op.inter openP,⟨y s,inside ?_,inner⟩,fun z hz => hz.2,?_,
    fun w _ x sol initial t ht => M.agrees x sol w initial t ht⟩
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos sp] using sr
  · intro O ho sub
    filter_upwards [attract O ho sub] with t h
    intro w hw'
    apply h
    rw [← eq]
    exact hw'.1

def Separated (C : Packet n m k) : Prop :=
  ∀ a b, a ≠ b → ∃ i, (∃ j, (C.face a).order j = i) ∧ (∀ j, (C.face b).order j ≠ i)

instance : Decidable (Separated C) := by unfold Separated; infer_instance

/-- Existence and attraction of the labelled cycle with a full-dimensional
positive basin. The cycle stays strictly below every upper box face, so the
box contains a neighborhood of it in the nonnegative orthant. -/
def Conclusion (C : Packet n m k) (G : Geometry n k) : Prop :=
  Nonempty (Model (G.ambient C).field (G.ambient C).upper) ∧
  ∀ M : Model (G.ambient C).field (G.ambient C).upper,
  ∃ p : Fin k → Space C G, (∀ a i, (p a).val i = (C.node a i : ℝ)) ∧
  ∃ e : Fin k → ℝ → Space C G, (∀ a, Evolution M (e a)) ∧
    (∀ a t i, 0 < (e a t).val i ↔ ∃ j, (C.face a).order j = i) ∧
    (∀ a, Tendsto (e a) atBot (𝓝 (p a))) ∧
    (∀ a, Tendsto (e a) atTop (𝓝 (p (a+1)))) ∧
    (∀ a b, a ≠ b → Disjoint (range (e a)) (range (e b))) ∧
    (closure (⋃ a, range (e a)) ⊆ {z | ∀ i, z.val i < (G.ambient C).upper i}) ∧
    CharacteristicAttraction.CycleStable (fun z t => M.flow t z) (closure (⋃ a, range (e a))) ∧
    PositiveBasin M (closure (⋃ a, range (e a)))

theorem conclude_of_conditions (fit : C.Fits) (valid : ∀ a, (C.face a).Conditions) (geo : G.Valid C)
    (strict : ∀ i, (G.ambient C).capRate i < 0) (sep : Separated C) : G.Conclusion C := by
  refine ⟨(G.ambient C).model_of_caps geo.1,?_⟩
  intro M
  obtain ⟨p,pval,e,law,supp,past,future,stable⟩ := attracts_of_conditions fit valid geo M
  have disjoint (a b : Fin k) (ne : a ≠ b) : Disjoint (range (e a)) (range (e b)) := by
    obtain ⟨i,here,there⟩ := sep a b ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ ⟨u,eq⟩
    have hp := (supp a t i).mpr here
    rw [← eq] at hp
    obtain ⟨j,hj⟩ := (supp b u i).mp hp
    exact there j hj
  refine ⟨p,pval,e,law,supp,past,future,disjoint,?_,stable,
    positive geo ⟨e 0 0,subset_closure (mem_iUnion.mpr ⟨0,0,rfl⟩)⟩ stable⟩
  have entire (x : ℝ → Space C G) (ode : Evolution M x) (t : ℝ) (i : Fin n) :
      (x t).val i < (G.ambient C).upper i := by
    apply lt_of_le_of_ne ((x t).property.2 i)
    intro contact
    have mx : IsLocalMax (fun s => (x s).val i) t :=
      .of_forall fun s => ((x s).property.2 i).trans_eq contact.symm
    have zero := mx.hasDerivAt_eq_zero (hasDerivAt_pi.mp (evolution_deriv M ode t) i)
    have upper := (G.ambient C).rate_at_cap (x t).val (x t).property i contact
    have neg : (G.ambient C).capRate i < (0:ℝ) := by exact_mod_cast strict i
    have pos : 0 < (x t).val i := by
      rw [contact]; change 0 < ((G.ambient C).cap i : ℝ)
      exact_mod_cast (geo.1 i).1
    exact (mul_neg_of_pos_of_neg pos (upper.trans_lt neg)).ne zero
  have op : IsOpen {z : Space C G | ∀ i, z.val i < (G.ambient C).upper i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  apply closure_edges_inside e (fun a =>
    (continuous_iff_continuousAt.mpr fun t => (evolution_deriv M (law a) t).continuousAt).subtype_mk _)
    p (fun a => a+1) past future op _ (fun a => entire (e a) (law a))
  intro a i
  rw [pval]
  by_cases mem : ∃ j, (C.face a).order j = i
  · obtain ⟨j,rfl⟩ := mem
    have q := (fit.1 a).2.2.2.1 ((C.face a).order j)
    rw [extend_at (inj fit a)] at q
    change (_ : ℝ) < (G.cap _ : ℝ)
    rw [← q,← geo.2.1]
    exact_mod_cast (valid a).2.1.2.2.1 j
  · have q := (fit.1 a).2.2.2.1 i
    rw [extend_off _ (fun j h => mem ⟨j,h⟩)] at q
    change (_ : ℝ) < ((G.ambient C).cap i : ℝ)
    rw [← q,Rat.cast_zero]; exact_mod_cast (geo.1 i).1

theorem conclude (fit : C.Fits) (valid : ∀ a, (C.face a).Valid) (geo : G.Valid C)
    (strict : ∀ i, (G.ambient C).capRate i < 0) (sep : Separated C) : G.Conclusion C :=
  conclude_of_conditions fit (fun a => (C.face a).conditions (valid a)) geo strict sep

end
end Maths.LotkaVolterraRelayReduction.CertifiedCycle.Geometry
