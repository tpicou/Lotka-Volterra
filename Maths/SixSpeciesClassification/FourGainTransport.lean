import Maths.SixSpeciesClassification.FourGainDirect
import Maths.SixSpeciesClassification.FourGainPlan
import Maths.SixSpeciesClassification.SizedAssignment

/-! Transport the direct cofactor inequalities to the four-species
gain graph. Transposition reverses the cycle. We permute the products
before dividing, since a single normalized gain need not transpose. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.FourGain
open Assignment

set_option maxHeartbeats 2000000

private def label (t : Fin 4) : Fin 6 := Fin.ofNat 6 t.val

private def nextSlot (t : Fin 4) : Fin 4 := t + 1

variable {D : Fin 6 → Fin 6 → ℝ}

private theorem Direct.consecutive (h : Direct D) (t : Fin 4) :
    Tri D (label t) (label (nextSlot t)) (label (nextSlot (nextSlot t))) := by
  fin_cases t
  · exact h.t0
  · exact h.t1
  · exact h.t2
  · exact h.t3

private theorem Quad.rotate {i j k l : Fin 6} (h : Quad D i j k l) :
    Quad D j k l i := by
  simpa only [Quad,mul_assoc,mul_comm,mul_left_comm] using h

private theorem Direct.around (h : Direct D) (t : Fin 4) :
    Quad D (label t) (label (nextSlot t)) (label (nextSlot (nextSlot t)))
      (label (nextSlot (nextSlot (nextSlot t)))) := by
  fin_cases t
  · exact h.q
  · exact h.q.rotate
  · exact h.q.rotate.rotate
  · exact h.q.rotate.rotate.rotate

private theorem reindex (C : Fin 6 → Fin 6 → ℝ) (row : Fin 4 → Fin 6)
    (ρ : Fin 4 → Fin 4) (rev : Bool)
    (entries : ∀ i j, D (label (ρ i)) (label (ρ j)) =
      if rev then C (row j) (row i) else C (row i) (row j))
    (steps : ∀ i, if rev then nextSlot (ρ (nextSlot i)) = ρ i
      else ρ (nextSlot i) = nextSlot (ρ i))
    (h : Direct D) :
    (∀ i, Tri C (row i) (row (i+1)) (row (i+2))) ∧ Quad C (row 0) (row 1) (row 2) (row 3) := by
  have two (i : Fin 4) : nextSlot (nextSlot i) = i + 2 := by decide +revert
  cases rev
  · simp only [Bool.false_eq_true,ite_false] at entries steps
    constructor
    · intro i
      rw [← two]
      change Tri C (row i) (row (nextSlot i)) (row (nextSlot (nextSlot i)))
      simpa only [Tri,← steps,entries] using h.consecutive (ρ i)
    · change Quad C (row 0) (row (nextSlot 0)) (row (nextSlot (nextSlot 0)))
        (row (nextSlot (nextSlot (nextSlot 0))))
      simpa only [Quad,← steps,entries] using h.around (ρ 0)
  · simp only [ite_true] at entries steps
    constructor
    · intro i
      rw [← two]
      change Tri C (row i) (row (nextSlot i)) (row (nextSlot (nextSlot i)))
      have ht := h.consecutive (ρ (nextSlot (nextSlot i)))
      simp only [Tri,steps,entries] at ht
      simpa only [Tri,mul_assoc,mul_comm,mul_left_comm] using ht
    · have hq := h.around (ρ (nextSlot (nextSlot (nextSlot 0))))
      simp only [Quad,steps,entries] at hq
      change Quad C (row 0) (row (nextSlot 0)) (row (nextSlot (nextSlot 0)))
        (row (nextSlot (nextSlot (nextSlot 0))))
      simpa only [Quad,mul_assoc,mul_comm,mul_left_comm] using hq

private theorem ratios (C : Fin 6 → Fin 6 → ℝ) (row : Fin 4 → Fin 6)
    (diag : ∀ i, 0 < C i i) (h : (∀ i, Tri C (row i) (row (i+1)) (row (i+2))) ∧
      Quad C (row 0) (row 1) (row 2) (row 3)) : Bounds row C := by
  constructor
  · intro t
    unfold triangle crossing
    rw [div_mul_div_comm,div_mul_div_comm,
      div_le_iff₀ (mul_pos (mul_pos (diag _) (diag _)) (diag _)),one_mul]
    simpa only [Tri,mul_assoc] using h.1 t
  · unfold quadrangle crossing
    rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
      div_le_iff₀ (mul_pos (mul_pos (mul_pos (diag _) (diag _)) (diag _)) (diag _)),one_mul]
    simpa only [Quad,mul_assoc] using h.2

private theorem remove_scale (C : Fin 6 → Fin 6 → ℝ) (row : Fin 4 → Fin 6)
    (d : ℝ) (hd : 0 < d) (h : Bounds row (fun i j => d * C i j)) : Bounds row C := by
  have scaled (t : ℝ) : max (d*t) 0 = d * max t 0 := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht,mul_zero,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd.le ht)]
    · rw [max_eq_left ht,max_eq_left (mul_nonneg hd.le ht)]
  have cancel (i j : Fin 6) : crossing (fun i j => d * C i j) i j = crossing C i j := by
    unfold crossing
    rw [scaled,mul_div_mul_left _ _ hd.ne']
  exact ⟨fun t => by simpa only [triangle,cancel] using h.tri t,
    by simpa only [quadrangle,cancel] using h.quad⟩

/-- The signed inclusion test uses the same coordinates as Assignment.contains.
The slot test checks cyclic order in either orientation. -/
private def directValid (a : Assignment) (k : RingKey) : Bool :=
  a.host.size == 4 && k.2.1 == 4 && injects 6 a.species && a.contains k &&
    (List.finRange 4).all fun t =>
      let ρ := mapAt 4 a.slots
      mapAt 6 a.species (readIndex k.2.2 t.val) == label (ρ t) &&
      if a.rev then nextSlot (ρ (nextSlot t)) == ρ t else ρ (nextSlot t) == nextSlot (ρ t)

private theorem direct_provides (a : Assignment) (k : RingKey)
    (h : directValid a k = true) (bound : DirectBound a.host) : Provides k := by
  intro σ B hs hp
  simp only [directValid,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨_,perm⟩,sub⟩,slots⟩ := h
  have inj : Function.Injective (mapAt 6 a.species) := by
    simp only [injects,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq] at perm
    exact fun i j e => (perm i j).resolve_left (not_not.mpr e)
  let π : Equiv.Perm (Fin 6) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  let ρ := mapAt 4 a.slots
  let row (t : Fin 4) : Fin 6 := readIndex k.2.2 t.val
  have matchAt (i : Fin 4) : π (row i) = label (ρ i) :=
    eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp slots i (List.mem_finRange _))).1
  have steps (i : Fin 4) : if a.rev then nextSlot (ρ (nextSlot i)) = ρ i
      else ρ (nextSlot i) = nextSlot (ρ i) := by
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp slots i (List.mem_finRange _))).2
    split at ok
    · rename_i h
      rw [ite_eq_left h]
      exact eq_of_beq ok
    · rename_i h
      rw [ite_eq_right h]
      exact eq_of_beq ok
  let A := Matrix.of (-B)
  let T := mapped A σ π a.rev
  let C (i j : Fin 6) := A⁻¹ (σ i) (σ j)
  have tp : PrincipalGrowth.PrincipalPositive 6 T := mapped_principal A σ π a.rev hp
  have pos : 0 < T.det := tp.1
  have unit : IsUnit T.det := isUnit_iff_ne_zero.mpr pos.ne'
  have cert : Direct (fun i j => T.adjugate i j) :=
    bound _ (a.weak_of_contains k sub π σ B (fun _ => rfl) hs)
  have diag (i : Fin 6) : 0 < T.det * C i i := by
    apply mul_pos pos
    have hd : 0 < A.adjugate (σ i) (σ i) := by
      rw [PrincipalExtension.adjugate_diag_subtype]
      exact PrincipalRestriction.det_submatrix_pos A hp _ Subtype.val_injective
    have ha : 0 < A.det := hp.1
    rw [adjugate_entry A (isUnit_iff_ne_zero.mpr ha.ne')] at hd
    exact pos_of_mul_pos_right hd ha.le
  refine remove_scale C row T.det pos (ratios _ _ diag (reindex _ _ ρ a.rev ?_ steps cert))
  intro i j
  rw [adjugate_entry T unit,← matchAt,← matchAt]
  unfold T
  rw [mapped_inverse]
  cases rev : a.rev <;> simp only [mapped,Matrix.of_apply,Equiv.symm_apply_apply,C,
    Bool.false_eq_true,ite_true,ite_false]

def directPlaced (qs : List RingKey) (hosts : List Template) (asgn : List Assignment) : Bool :=
  qs.length == asgn.length &&
    (qs.zip asgn).all (fun (q,a) => hosts.contains a.host && directValid a q)

theorem direct_provide_all {qs : List RingKey} {hosts : List Template}
    {asgn : List Assignment} (ok : directPlaced qs hosts asgn = true)
    (bounds : ∀ u ∈ hosts, DirectBound u) : ∀ k ∈ qs, Provides k := by
  intro k hk
  obtain ⟨len,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hk
  have hj : i < asgn.length := by rwa [← eq_of_beq len]
  have mem : (qs[i],asgn[i]) ∈ qs.zip asgn :=
    List.mem_iff_getElem.mpr ⟨i,by simp [List.length_zip,hi,hj],by simp⟩
  obtain ⟨inside,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests _ mem)
  exact direct_provides _ _ h (bounds _ (List.contains_iff_mem.mp inside))

end Maths.SixSpeciesClassification.CondensedReturns.FourGain
