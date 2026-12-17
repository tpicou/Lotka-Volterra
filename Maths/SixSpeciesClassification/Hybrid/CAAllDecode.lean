import Maths.SixSpeciesClassification.Hybrid.CAAllRows

/-! Positivity on the occupied faces gives the single and pair gains.
The signed group and the nine-term mean are checked in canonical order. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem mem (m : ℕ) (i : Label) :
    label i ∈ maskFace m ↔ CAAll.bit m i = true := by
  simp only [maskFace,Finset.mem_filter,Finset.mem_univ,true_and,ProfileACanonical.present,
    label_idx,CAAll.bit]

private theorem ne_top (m : ℕ) (hm : m ∈ CAAll.masks) : (Finset.univ : Face) ≠ maskFace m := by
  simp only [CAAll.masks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem separate (m n : ℕ) (hm : m ∈ CAAll.masks) (hn : n ∈ CAAll.masks)
    (ne : m ≠ n) : maskFace m ≠ maskFace n := by
  have h : ∀ s ∈ CAAll.masks, ∀ t ∈ CAAll.masks, s ≠ t → maskFace s ≠ maskFace t := by
    decide +kernel
  exact h m hm n hn ne

private theorem list_sum (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group) (f : Face → ℝ) :
    ∑ S, w S * f S =
      CAAll.dot (fun m => w (maskFace m)) (fun m => f (maskFace m)) CAAll.masks := by
  have h : ∑ S ∈ group, w S * f S = ∑ S, w S * f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h,group,
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton]
  simp only [CAAll.masks,CAAll.dot,add_zero]

theorem normalized {K : Interaction} {q r : State}
    (diag : ∀ i, K i i < 0) (fit : Fits key K)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-K))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita K r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (mass : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < formalFace K r S i)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ∃ p v x, CAAll.Faces p v x ∧ ∀ i, CAAll.dot v (fun m => CA.rate p (x m) i) CAAll.masks =
      (∑ S, w S * formalRate K r S (label i)) / speed K (label i) := by
  obtain ⟨p,scale⟩ := model r diag fit
  let v (m : ℕ) := w (maskFace m)
  let x (m : ℕ) (i : Label) := formalFace K r (maskFace m) (label i)
  have rt (m : ℕ) (i : Label) : CA.rate p (x m) i =
      formalRate K r (maskFace m) (label i) / speed K (label i) := scale (maskFace m) i
  have gain (m : ℕ) (i : Label) (a : 0 < formalRate K r (maskFace m) (label i)) :
      0 < CA.rate p (x m) i := by
    rw [rt]
    exact div_pos a (neg_pos.mpr (diag _))
  have off (m : ℕ) (i : Label) (hi : label i ∉ maskFace m) : CAAll.bit m i = false := by
    cases h : CAAll.bit m i
    · rfl
    · exact False.elim (hi ((mem m i).mpr h))
  have pos (m : ℕ) (hm : 0 < v m) := physical (maskFace m) hm
  have absent (m : ℕ) := formalFace_absent K r (maskFace m)
  have res (m : ℕ) := formalRate_resident_of_principal K r principal (maskFace m)
  refine ⟨p,v,x,⟨fun m _ => nn _,?_,?_,?_,?_,?_⟩,?_⟩
  · have h := list_sum w nn support (fun _ => 1)
    simp only [mul_one,mass] at h
    exact (zero_lt_one : (0:ℝ) < 1).trans_eq h
  · intro m _ wm i hi
    have h := (mem m i).mpr hi
    refine ⟨pos m wm (label i) h,?_⟩
    rw [rt,res m (label i) h,zero_div]
  · intro m _ _ i hi
    exact absent m (label i) (fun a => Bool.false_ne_true (hi.symm.trans ((mem m i).mp a)))
  · intro m hm wm
    obtain ⟨j,hj⟩ := PortfolioNestedResident.competing (r := r) (X := q)
      (Y := formalFace K r (maskFace m)) principal (ne_top m hm) (fun i _ => hq i)
      (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => eq i) (pos m wm) (absent m) (res m)
    obtain ⟨i,rfl⟩ := onto j
    rcases hj with ⟨_,_,h⟩ | ⟨_,h,_⟩
    · exact ⟨i,gain m i h⟩
    · exact (h (Finset.mem_univ _)).elim
  · intro m hm n hn ne wm wn
    obtain ⟨j,hj⟩ := PortfolioNestedResident.competing (r := r)
      (X := formalFace K r (maskFace m)) (Y := formalFace K r (maskFace n))
      principal (separate m n hm hn ne) (pos m wm) (absent m) (res m)
      (pos n wn) (absent n) (res n)
    obtain ⟨i,rfl⟩ := onto j
    rcases hj with ⟨a,b,h⟩ | ⟨a,b,h⟩
    · exact Or.inr ⟨i,off n i b,(mem m i).mp a,gain n i h⟩
    · exact Or.inl ⟨i,off m i b,(mem n i).mp a,gain m i h⟩
  · intro i
    rw [list_sum w nn support (fun S => formalRate K r S (label i))]
    simp only [CAAll.masks,CAAll.dot,add_zero,v,rt,← mul_div_assoc,← add_div]

open Lean Elab Command in
run_cmd do
  for decl in #[``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
