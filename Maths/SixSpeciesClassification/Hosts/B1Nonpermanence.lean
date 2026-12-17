import Maths.SixSpeciesClassification.Hosts.B1Return

/-! Unconditional non-permanence of the original B1 realization and printed seed. -/
namespace B1Localization
open Maths.Counterexample Maths.SixSpeciesClassification
open B1Realization ProfileACompactFlow Set Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_box :
    ∃ U : State, (∀ i, 1 ≤ U i) ∧ (∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita A r x i < 0) ∧
      Nonempty (Flow U) := by
  let rank : Fin 6 → ℕ := ![0,2,5,3,1,4]
  have ranked : DissipativeBounds.PositiveRanked A rank := by
    have calcRank : ∀ i j : Fin 6, j ≠ i → 0 < Terminal.b1.interaction i j → rank j < rank i := by
      decide +kernel
    intro i j h p
    unfold A at p
    exact calcRank i j h (by exact_mod_cast p)
  have diag : ∀ i, A i i < 0 := by
    have h : ∀ i : Fin 6, Terminal.b1.interaction i i < 0 := by decide +kernel
    unfold A
    exact fun i => by exact_mod_cast h i
  obtain ⟨U,hu,wall⟩ := DissipativeBox.exists_inward_box A r (fun _ => 1) rank ranked diag
  have strict : ∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita A r x i < 0 :=
    fun x hx i eq => (wall x (fun j => ⟨hx.1 j,hx.2 j⟩) i eq).trans_lt (by norm_num)
  refine ⟨U,fun i => (hu i).2,strict, CompactBoxFlow.exists_model _ (smooth_vectorField A r) U
    (fun i => (hu i).1.le) ?_ ?_⟩
  · intro x _ i eq
    simp [vectorField,eq]
  · intro x hx i eq
    exact mul_nonpos_of_nonneg_of_nonpos (hx.1 i) (strict x hx i eq).le

private def line {U : State} (hu : ∀ i, 1 ≤ U i) (t : ℝ) : Box U :=
  ⟨fun i => if i = 0 then max 0 (min 1 t) else 1, by
    constructor
    · intro i; change 0 ≤ if i = 0 then max 0 (min 1 t) else 1
      split_ifs <;> first | exact le_max_left _ _ | exact zero_le_one
    · intro i; change (if i = 0 then max 0 (min 1 t) else 1) ≤ U i
      split_ifs
      · exact (max_le zero_le_one (min_le_left _ _)).trans (hu _)
      · exact hu _⟩

private theorem line_cont {U : State} (hu : ∀ i, 1 ≤ U i) : Continuous (line hu) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases h : i = 0 <;> simp [h] <;> fun_prop

private theorem product_zero {U : State} (x : Box U) :
    monomial w x = 0 ↔ ∃ f, x ∈ facet U f := by
  have weights : ∀ i, 0 < w i := by decide +kernel
  constructor
  · intro h
    by_contra! no
    have pos : 0 < monomial w x := (monomial_pos w x).mpr fun i _ =>
      (supp_mem x i).mpr (lt_of_le_of_ne (x.property.1 i) (Ne.symm (no i)))
    linarith
  · rintro ⟨f,hf⟩
    exact Finset.prod_eq_zero (Finset.mem_univ f) (by
      change x.val f ^ w f = 0
      rw [show x.val f = 0 from hf,zero_pow (weights f).ne'])

/-- The time-T image of the whole compact strip lies in its relative interior. -/
theorem strict_strip {U : State} (hu : ∀ i, 1 ≤ U i) (m : Flow U) :
    ∃ (L : Set (Box U)) (T : ℝ), IsCompact L ∧ 0 < T ∧
      (∃ y ∈ L, ∀ i, 0 < y.val i) ∧ ∀ y ∈ L,
      m.flow T y ∈ _root_.interior L ∧
        (∫ t in (0:ℝ)..T, observable U w (m.flow t y)) < -(139/400:ℝ)*T := by
  let z := line hu 0
  have rich : 0 < score z := by
    apply (score_pos z).mpr
    refine ⟨3,fun i hi => (supp_mem z i).mpr ?_⟩
    have missing : ∀ j ∈ members (node 3), j ≠ 0 := by decide +kernel
    simp [z,line,missing i hi]
  obtain ⟨a,ha,small,T,hT,ret⟩ := boundary_return m (score z) rich
  let K := {x : Box U | a ≤ score x}
  let W (x : Box U) := ∫ t in (0:ℝ)..T, observable U w (m.flow t x)
  have hcW : Continuous W := BoundaryRepulsion.continuous_orbit_integral _ m.continuous _
    (observable U w).continuous hT.le
  let O := {x : Box U | a < score (m.flow T x)} ∩ {x | W x < -(139/400:ℝ)*T}
  have op : IsOpen O := (isOpen_lt continuous_const
    (score_cont.comp (m.continuous.comp (continuous_const.prodMk continuous_id)))).inter
    (isOpen_lt hcW continuous_const)
  obtain ⟨δ,hδ,strip⟩ := TerminalTrap.compact_sublevel (N:=K)
    (isClosed_le continuous_const score_cont).isCompact op (monomial_cont w)
    (fun x _ => monomial_nn w x) (by
      intro x hx hzero
      obtain ⟨f,hf⟩ := (product_zero x).mp hzero
      exact ret f x hf hx)
  let L := {x : Box U | a ≤ score x ∧ monomial w x ≤ δ}
  have start : ∃ y ∈ L, ∀ i, 0 < y.val i := by
    have pz : monomial w z = 0 := (product_zero z).mpr ⟨0, by simp [z,line,facet]⟩
    have near := ((score_cont.comp (line_cont hu)).continuousAt (x:=0)).eventually
      (lt_mem_nhds (show a < score (line hu 0) from small))
    have nearP := ((monomial_cont w).comp (line_cont hu)).continuousAt (x:=0) |>.eventually
      (gt_mem_nhds (show monomial w (line hu 0) < δ from pz.trans_lt hδ))
    have lim : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn,hp⟩ := (lim.eventually (near.and nearP)).exists
    let y := line hu (1/((n:ℝ)+1))
    refine ⟨y,⟨hn.le,hp.le⟩,?_⟩
    intro i
    dsimp [y,line]
    split_ifs
    · exact lt_of_lt_of_le (lt_min zero_lt_one (by positivity)) (le_max_right _ _)
    · norm_num
  have closed : IsClosed L := (isClosed_le continuous_const score_cont).inter
    (isClosed_le (monomial_cont w) continuous_const)
  refine ⟨L,T,closed.isCompact,hT,start,?_⟩
  intro y hy
  obtain ⟨high,neg⟩ := strip y hy.1 hy.2
  change W y < -(139/400:ℝ)*T at neg
  refine ⟨?_,neg⟩
  let inner := {x : Box U | a < score x} ∩ {x | monomial w x < δ}
  have opInner : IsOpen inner := (isOpen_lt continuous_const score_cont).inter
    (isOpen_lt (monomial_cont w) continuous_const)
  apply interior_maximal (show inner ⊆ L from fun _ hx => ⟨hx.1.le,hx.2.le⟩) opInner
  refine ⟨high,?_⟩
  change monomial w (m.flow T y) < δ
  rw [monomial_flow m w T hT.le]
  by_cases zero : monomial w y = 0
  · simpa [zero] using hδ
  · apply lt_of_lt_of_le _ hy.2
    apply mul_lt_of_lt_one_right (lt_of_le_of_ne (monomial_nn _ _) (Ne.symm zero))
    exact Real.exp_lt_one_iff.mpr (neg.trans (mul_neg_of_neg_of_pos (by norm_num) hT))

/-- One region, an actual positive start and a single return time, uniformly
for every forward solution of the displayed six-species ecological system. -/
theorem terminal_windows :
    ∃ N : Set State, (∃ z ∈ N, ∀ i, 0 < z i) ∧ ∃ T > (0:ℝ),
      ∀ x, Maths.LotkaVolterra.Solution A r x → x 0 ∈ N →
        x T ∈ N ∧ ContractingWindows.window A r w x T < -(139/400:ℝ)*T := by
  obtain ⟨U,hu,_,⟨m⟩⟩ := actual_box
  obtain ⟨L,T,_,hT,⟨z,hz,hp⟩,ret⟩ := strict_strip hu m
  refine ⟨Subtype.val '' L,⟨z.val,⟨z,hz,rfl⟩,hp⟩,T,hT,?_⟩
  rintro x sol ⟨y,hy,h0⟩
  have agree := m.agrees x (fun t ht => hasDerivAt_pi.mpr (sol t ht)) y h0.symm
  obtain ⟨hit,neg⟩ := ret y hy
  refine ⟨⟨m.flow T y,interior_subset hit,(agree T hT.le).symm⟩,lt_of_eq_of_lt ?_ neg⟩
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT.le] at ht
  change (∑ i, (w i : ℝ) * Maths.LotkaVolterra.growth A r (x t) i) = observable U w (m.flow t y)
  rw [agree t ht.1, observable_apply]
  rfl

theorem B1_not_permanent : ¬ Maths.LotkaVolterra.Permanent A r := by
  obtain ⟨N,start,T,hT,windows⟩ := terminal_windows
  exact ContractingWindows.not_permanent w N start hT (c := -(139/400:ℝ)*T)
    (mul_neg_of_neg_of_pos (by norm_num) hT)
    (fun x sol hx _ => ⟨(windows x sol hx).1,(windows x sol hx).2.le⟩)

theorem named_B1_failure {s : Seed} (hs : s ∈ catalogue) (name : s.name = "B1".toList) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Fin 6 => (s.integerEntry i j : ℝ)) := by
  have signs : ∀ s ∈ catalogue, s.name = "B1".toList → ∀ i j : Fin 6,
      (Terminal.b1.interaction i j < 0 ↔ s.integerEntry i j < 0) ∧
      (0 < Terminal.b1.interaction i j ↔ 0 < s.integerEntry i j) := by decide +kernel
  intro permanent
  apply B1_not_permanent
  apply permanent A _ r ⟨face 63,positive_equilibrium⟩
  intro i j
  change ((Terminal.b1.interaction i j : ℝ) < 0 ↔ (s.integerEntry i j : ℝ) < 0) ∧
    (0 < (Terminal.b1.interaction i j : ℝ) ↔ 0 < (s.integerEntry i j : ℝ))
  exact_mod_cast signs s hs name i j

/-- The actual last row in the locked 49-entry catalogue. -/
def B1seed : Seed := catalogue[48]'(by decide +kernel)

theorem B1_not_qualitatively_permanent :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Fin 6 => (B1seed.integerEntry i j : ℝ)) :=
  named_B1_failure (List.getElem_mem _) (by decide +kernel)

#print axioms terminal_windows
#print axioms B1_not_permanent
#print axioms B1_not_qualitatively_permanent
end
end B1Localization
