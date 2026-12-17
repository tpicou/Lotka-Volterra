import Maths.SixSpeciesClassification.Hybrid.FilteredRows

/-! Transport the entire weighted sum, including faces of zero weight.
Feasibility is used only for occupied faces. The sign reversal test follows from the principal minor hypothesis. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFilteredResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent formalRate_resident_of_principal)

open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem slot_mem (m : ℕ) (i : Species) :
    i ∈ maskFace m ↔ m.testBit i.val = true := by
  simp only [maskFace,ProfileACanonical.present,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem lift_face (pt : Point) {S : Face} (h : S ∈ group pt) :
    ∃ m ∈ masks pt, maskFace m = S := by
  cases pt <;> simp only [group,Finset.mem_insert,Finset.mem_singleton] at h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨15,by decide +kernel,rfl⟩
    · exact ⟨39,by decide +kernel,rfl⟩
    · exact ⟨54,by decide +kernel,rfl⟩
    · exact ⟨60,by decide +kernel,rfl⟩
    · exact ⟨29,by decide +kernel,rfl⟩
    · exact ⟨56,by decide +kernel,rfl⟩
    · exact ⟨57,by decide +kernel,rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨29,by decide +kernel,rfl⟩
    · exact ⟨15,by decide +kernel,rfl⟩
    · exact ⟨39,by decide +kernel,rfl⟩
    · exact ⟨54,by decide +kernel,rfl⟩
    · exact ⟨60,by decide +kernel,rfl⟩
    · exact ⟨50,by decide +kernel,rfl⟩
    · exact ⟨58,by decide +kernel,rfl⟩

private theorem list_sum (pt : Point) (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group pt) (f : Face → ℝ) :
    ∑ S, w S*f S = FilteredPentagon.total (fun m => w (maskFace m)*f (maskFace m)) (masks pt) := by
  have h : ∑ S ∈ group pt, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h]
  cases pt <;> rw [group,
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton] <;> simp only [masks,FilteredSigns.masks1706,FilteredSigns.masks1723,
    FilteredPentagon.total,add_zero]

theorem normalized (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (mass : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < formalFace B r S i)
    (support : ∀ S, 0 < w S → S ∈ group pt)
    (mean : ∀ i, (∑ S, w S * formalRate B r S i) ≤ 0) :
    ∃ p v x, host pt p ∧ FilteredPentagon.Pool p (masks pt) v x := by
  obtain ⟨p,hp,rev,scaled⟩ := model pt diag fit principal hq eq
  let v (m : ℕ) := w (maskFace m)
  let x (m : ℕ) (i : Species) := 1 - population pt B r q (maskFace m) i
  have scale (m : ℕ) (i : Species) : p.G (x m) i =
      formalRate B r (maskFace m) i / speed B q i := scaled (maskFace m) i
  refine ⟨p,v,x,hp,rev,fun m _ => nn _,?_,?_,?_,?_,?_⟩
  · by_contra missing
    have hz : ∑ S, w S ≤ 0 := by
      apply Finset.sum_nonpos
      intro S _
      apply not_lt.mp
      intro hit
      obtain ⟨m,hm,rfl⟩ := lift_face pt (support S hit)
      exact missing ⟨m,hm,hit⟩
    rw [mass] at hz
    exact one_pos.not_ge hz
  · intro m _ i hi
    have ho : i ∉ maskFace m := fun h => Bool.false_ne_true (hi.symm.trans ((slot_mem m i).mp h))
    change 1 - formalFace B r (maskFace m) i / q i = 1
    rw [formalFace_absent B r _ _ ho,zero_div,sub_zero]
  · intro m _ i hi
    have hr := (slot_mem m i).mpr hi
    rw [scale,formalRate_resident_of_principal B r principal _ _ hr,zero_div]
  · intro m _ hit i hi
    exact sub_lt_self _ (div_pos (physical _ hit _ ((slot_mem m i).mpr hi)) (hq _))
  · intro i
    have hs : 0 < speed B q i := mul_pos (neg_pos.mpr (diag i)) (hq i)
    have h := div_nonpos_of_nonpos_of_nonneg (mean i) hs.le
    rw [list_sum pt w nn support (fun S => formalRate B r S i)] at h
    have dist (ms : List ℕ) : FilteredPentagon.total (fun m => v m * p.G (x m) i) ms =
        FilteredPentagon.total (fun m => v m * formalRate B r (maskFace m) i) ms / speed B q i := by
      induction ms with
      | nil => exact (zero_div _).symm
      | cons m ms ih => rw [FilteredPentagon.total,FilteredPentagon.total,ih,scale,← mul_div_assoc,add_div]
    rw [dist]
    exact h

open Lean Elab Command in
run_cmd do
  for decl in #[``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFilteredResident
