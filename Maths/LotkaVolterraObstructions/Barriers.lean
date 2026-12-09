import Maths.LotkaVolterraObstructions.Semiflow

/-! Compact forward-invariant superlevels with an inward derivative at their boundary. -/
namespace RelayChain.Barriers
open Family Filter Set Topology
noncomputable section

def Invariant {m : ℕ} (K : Set (Orthant m)) : Prop :=
  ∀ z ∈ K, ∀ t ≥ 0, flow t z ∈ K

private theorem nonneg_of_inward {f : ℝ → ℝ} (hd : ∀ t ≥ 0, DifferentiableAt ℝ f t)
    (hzero : 0 ≤ f 0) (hg : ∀ t ≥ 0, f t = 0 → ∃ g > 0, HasDerivAt f g t)
    (T : ℝ) (hT : 0 ≤ T) : 0 ≤ f T := by
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (a := 0) (b := T) (f := fun t => -f t) (f' := fun t => -deriv f t)
    (B := fun _ => 0) (B' := fun _ => 0)
    (fun t ht => (hd t ht.1).continuousAt.neg.continuousWithinAt)
    (fun t ht => (hd t ht.1).hasDerivAt.neg.hasDerivWithinAt)
    (by simpa using hzero) (fun t => hasDerivAt_const t (0:ℝ)) (by
      intro t ht he
      obtain ⟨g,hg,hder⟩ := hg t ht.1 (by simpa using he)
      simpa [hder.deriv] using hg)
    (x := T) ⟨hT,le_rfl⟩
  simpa using h

/-- Choose a positive cut so that its boundary lies in the good-derivative
region O. This simultaneously keeps a neighborhood of the distinguished point. -/
theorem protected_superlevel {m : ℕ} {K O : Set (Orthant m)} {a : Orthant m}
    (compact : IsCompact K) (inv : Invariant K) (ha : a ∈ interior K) (opened : IsOpen O)
    (U D : State m → ℝ) (hU : Differentiable ℝ U) (hD : Differentiable ℝ D)
    (hn : ∀ z ∈ K, 0 ≤ U z.val ∧ 0 ≤ D z.val)
    (good : ∀ z ∈ K, U z.val = 0 → z ∈ O ∧ 0 < D z.val) (atA : 0 < U a.val)
    (inward : ∀ {x : ℝ → State m}, Solution x → ∀ {t : ℝ}, 0 ≤ t →
      ∀ (z : Orthant m), x t = z.val → z ∈ K → z ∈ O → ∀ d : ℝ, 0 < U z.val →
        U z.val = d*D z.val → ∃ g > 0, HasDerivAt (fun s => U (x s)-d*D (x s)) g t) :
    ∃ L : Set (Orthant m), IsCompact L ∧ Invariant L ∧ a ∈ interior L ∧
      L ⊆ K ∧ ∀ z ∈ L, 0 < U z.val := by
  let w := fun z : Orthant m => U z.val / (|D z.val| + 1)
  have hw : Continuous w :=
    (hU.continuous.comp continuous_subtype_val).div
      ((hD.continuous.comp continuous_subtype_val).abs.add continuous_const)
      (fun _ => by positivity)
  let bad := (K ∩ Oᶜ) ∪ {a}
  have compactBad : IsCompact bad := (compact.inter_right opened.isClosed_compl).union isCompact_singleton
  obtain ⟨b,hb,hmin⟩ := compactBad.exists_isMinOn
    (show bad.Nonempty from ⟨a,Or.inr rfl⟩) hw.continuousOn
  have positive : 0 < w b := by
    apply div_pos _ (by positivity)
    rcases hb with ⟨hm,no⟩ | he
    · exact lt_of_le_of_ne (hn b hm).1 (fun h => no (good b hm h.symm).1)
    · exact (Set.mem_singleton_iff.mp he) ▸ atA
  let d := w b
  have above (z : Orthant m) (hz : z ∈ bad) : d*D z.val < U z.val := by
    have h := hmin hz
    change d ≤ U z.val / (|D z.val|+1) at h
    have h' := (le_div_iff₀ (by positivity : 0 < |D z.val|+1)).mp h
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [le_abs_self (D z.val)]) positive) h'
  let L := K ∩ {z : Orthant m | d*D z.val ≤ U z.val}
  have cu : Continuous (fun z : Orthant m => U z.val) := hU.continuous.comp continuous_subtype_val
  have cd : Continuous (fun z : Orthant m => d*D z.val) :=
    continuous_const.mul (hD.continuous.comp continuous_subtype_val)
  have strict : a ∈ interior L := by
    rw [interior_inter]
    refine ⟨ha,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset ((isOpen_lt cd cu).mem_nhds (above a (Or.inr rfl)))
      (fun z (h : d*D z.val < U z.val) => h.le)
  have nonzero (z : Orthant m) (hz : z ∈ K) (h : d*D z.val ≤ U z.val) : 0 < U z.val := by
    refine lt_of_le_of_ne (hn z hz).1 (fun hh => ?_)
    have hp := mul_pos positive (good z hz hh.symm).2
    linarith
  refine ⟨L,compact.inter_right (isClosed_le cd cu),?_,strict,inter_subset_left,fun z hz => nonzero z hz.1 hz.2⟩
  intro z hz T hT
  refine ⟨inv z hz.1 T hT,?_⟩
  let f := fun t => U (orbit z t)-d*D (orbit z t)
  have hd (t : ℝ) (ht : 0 ≤ t) : DifferentiableAt ℝ f t := by
    have ho := (orbit_sol z t ht).differentiableAt
    exact ((hU _).comp t ho).sub (((hD _).comp t ho).const_mul d)
  have h0 : d*D z.val ≤ U z.val := hz.2
  have bound := nonneg_of_inward hd (by simpa [f,orbit_zero] using sub_nonneg.mpr h0) (by
    intro t ht he
    let y := flow t z
    have hy := inv z hz.1 t ht
    have eqn : orbit z t = y.val := (flow_val ht z).symm
    have eqUD : U y.val = d*D y.val := by simpa [f,eqn,sub_eq_zero] using he
    have inO : y ∈ O := by
      by_contra no
      exact (above y (Or.inl ⟨hy,no⟩)).ne eqUD.symm
    exact inward (orbit_sol z) ht y eqn hy inO d (nonzero y hy eqUD.ge) eqUD) T hT
  simpa [f, flow_val hT, sub_nonneg] using bound

end
end RelayChain.Barriers
