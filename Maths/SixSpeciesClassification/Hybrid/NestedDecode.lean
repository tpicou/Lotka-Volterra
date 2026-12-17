import Maths.SixSpeciesClassification.Hybrid.NestedRows

/-! Positive-weight resident equilibria on the nine nested masks.
A single principal-minor comparison supplies both the positive invaders
against the full equilibrium and all the required two-face tests. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent formalRate_resident_of_principal)

noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option Elab.async false

open Matrix in
/-- For distinct feasible resident supports, at least one species of
the symmetric difference grows strictly where it is missing. -/
theorem competing {B : Interaction} {r X Y : State} {S T : Face}
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (ne : S ≠ T)
    (posX : ∀ i ∈ S, 0 < X i) (absX : ∀ i, i ∉ S → X i = 0)
    (eqX : ∀ i ∈ S, perCapita B r X i = 0)
    (posY : ∀ i ∈ T, 0 < Y i) (absY : ∀ i, i ∉ T → Y i = 0)
    (eqY : ∀ i ∈ T, perCapita B r Y i = 0) :
    ∃ i, (i ∈ S ∧ i ∉ T ∧ 0 < perCapita B r Y i) ∨
      (i ∈ T ∧ i ∉ S ∧ 0 < perCapita B r X i) := by
  have diff : X ≠ Y := by
    intro h
    apply ne
    apply Finset.ext
    intro i
    constructor
    · intro hi
      by_contra ho
      exact (posX i hi).ne' ((congrFun h i).trans (absY i ho))
    · intro hi
      by_contra ho
      exact (posY i hi).ne' ((congrFun h.symm i).trans (absX i ho))
  have calcRate (i : Species) :
      ((-B) *ᵥ (X - Y)) i = perCapita B r Y i - perCapita B r X i := by
    change (∑ j, -(B i j) * (X j - Y j)) =
      (r i + ∑ j, B i j * Y j) - (r i + ∑ j, B i j * X j)
    simp only [mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  obtain ⟨i,hi⟩ := PrincipalGrowth.sign_of_nonzero (-B) principal (X - Y) (sub_ne_zero.mpr diff)
  rw [calcRate] at hi
  change 0 < (X i - Y i) * (perCapita B r Y i - perCapita B r X i) at hi
  refine ⟨i,?_⟩
  by_cases hs : i ∈ S
  · by_cases ht : i ∈ T
    · rw [eqY i ht,eqX i hs,sub_self,mul_zero] at hi
      exact (lt_irrefl _ hi).elim
    · rw [absY i ht,eqX i hs,sub_zero,sub_zero] at hi
      exact Or.inl ⟨hs,ht,(mul_pos_iff_of_pos_left (posX i hs)).mp hi⟩
  · by_cases ht : i ∈ T
    · rw [absX i hs,eqY i ht,zero_sub,zero_sub,neg_mul_neg] at hi
      exact Or.inr ⟨ht,hs,(mul_pos_iff_of_pos_left (posY i ht)).mp hi⟩
    · rw [absX i hs,absY i ht,sub_self,zero_mul] at hi
      exact (lt_irrefl _ hi).elim

private theorem proper (pt : Point) {S : Face} (hs : S ∈ group pt) :
    (Finset.univ : Face) ≠ S := by
  simp only [group,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases pt <;> decide +kernel

private theorem list_sum (pt : Point) (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group pt) (f : Face → ℝ) :
    ∑ S, w S*f S =
      w (slot pt 25)*f (slot pt 25) +
      w (slot pt 27)*f (slot pt 27) +
      w (slot pt 28)*f (slot pt 28) +
      w (slot pt 30)*f (slot pt 30) +
      w (slot pt 34)*f (slot pt 34) +
      w (slot pt 35)*f (slot pt 35) +
      w (slot pt 49)*f (slot pt 49) +
      w (slot pt 50)*f (slot pt 50) +
      w (slot pt 60)*f (slot pt 60) := by
  have h : ∑ S ∈ group pt, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h, group,
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_singleton]
  simp only [add_assoc]

theorem normalized (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < formalFace B r S i)
    (support : ∀ S, 0 < w S → S ∈ group pt)
    (mean : ∀ i, (∑ S, w S * formalRate B r S i) ≤ 0) :
    ∃ p v x, Nested.Table p v x := by
  obtain ⟨p,norm,scaled⟩ := model pt diag fit hq eq
  let v (m : ℕ) := w (slot pt m)
  let x (m : ℕ) := population pt B r q (slot pt m)
  have scale (m : ℕ) (i : Species) : Nested.row p (x m) i =
      formalRate B r (slot pt m) (label pt i) / speed B q (label pt i) :=
    scaled (slot pt m) i
  have absent (m : ℕ) (i : Species) (hi : label pt i ∉ slot pt m) : x m i = 0 := by
    dsimp only [x,population]
    rw [formalFace_absent B r _ _ hi,zero_div]
  have resident (m : ℕ) (i : Species) (hi : label pt i ∈ slot pt m) : Nested.row p (x m) i = 0 := by
    have h : formalRate B r (slot pt m) (label pt i) = 0 :=
      formalRate_resident_of_principal B r principal _ _ hi
    rw [scale,h,zero_div]
  have live (m : ℕ) (i : Species) (hi : label pt i ∈ slot pt m) (hit : 0 < v m) :
      0 < x m i := div_pos (physical (slot pt m) hit (label pt i) hi) (hq _)
  have grows (m : ℕ) (i : Species) (h : 0 < formalRate B r (slot pt m) (label pt i)) :
      0 < Nested.row p (x m) i := by
    rw [scale]
    exact div_pos h (mul_pos (neg_pos.mpr (diag _)) (hq _))
  have onto : ∀ j, ∃ i, label pt i = j := (perm pt).surjective
  have gain (m : ℕ) (hm : 0 < v m) : ∃ i, 0 < Nested.row p (x m) i := by
    obtain ⟨j,hj⟩ := competing (r := r) (X := q) (Y := formalFace B r (slot pt m))
      principal (proper pt (support (slot pt m) hm)) (fun i _ => hq i)
      (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => eq i)
      (physical (slot pt m) hm) (formalFace_absent B r (slot pt m))
      (formalRate_resident_of_principal B r principal (slot pt m))
    obtain ⟨i,rfl⟩ := onto j
    rcases hj with ⟨_,_,h⟩ | ⟨_,hu,_⟩
    · exact ⟨i,grows m i h⟩
    · exact (hu (Finset.mem_univ _)).elim
  have pair (m n : ℕ) (hm : 0 < v m) (hn : 0 < v n) (ne : slot pt m ≠ slot pt n) :
      ∃ i, (label pt i ∈ slot pt m ∧ label pt i ∉ slot pt n ∧ 0 < Nested.row p (x n) i) ∨
        (label pt i ∈ slot pt n ∧ label pt i ∉ slot pt m ∧ 0 < Nested.row p (x m) i) := by
    obtain ⟨j,hj⟩ := competing (r := r) (X := formalFace B r (slot pt m))
      (Y := formalFace B r (slot pt n)) principal ne
      (physical (slot pt m) hm) (formalFace_absent B r (slot pt m))
      (formalRate_resident_of_principal B r principal (slot pt m))
      (physical (slot pt n) hn) (formalFace_absent B r (slot pt n))
      (formalRate_resident_of_principal B r principal (slot pt n))
    obtain ⟨i,rfl⟩ := onto j
    refine ⟨i,?_⟩
    rcases hj with ⟨hs,ht,h⟩ | ⟨ht,hs,h⟩
    · exact Or.inl ⟨hs,ht,grows n i h⟩
    · exact Or.inr ⟨ht,hs,grows m i h⟩
  refine ⟨p,v,x,norm,fun m => nn _,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,gain,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := list_sum pt w nn support (fun _ => 1)
    simp only [mul_one,total] at h
    exact h.symm
  · intro i
    have hp : 0 < speed B q (label pt i) :=
      mul_pos (neg_pos.mpr (diag (label pt i))) (hq (label pt i))
    have h := div_nonpos_of_nonpos_of_nonneg (mean (label pt i)) hp.le
    rw [list_sum pt w nn support (fun S => formalRate B r S (label pt i))] at h
    simp only [scale,v,← mul_div_assoc,← add_div]
    exact h
  · intro hm
    exact ⟨live 25 0 (by cases pt <;> decide +kernel) hm,
      resident 25 0 (by cases pt <;> decide +kernel),
      absent 25 1 (by cases pt <;> decide +kernel),
      absent 25 2 (by cases pt <;> decide +kernel),
      live 25 3 (by cases pt <;> decide +kernel) hm,
      resident 25 3 (by cases pt <;> decide +kernel),
      live 25 4 (by cases pt <;> decide +kernel) hm,
      resident 25 4 (by cases pt <;> decide +kernel),
      absent 25 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨live 27 0 (by cases pt <;> decide +kernel) hm,
      resident 27 0 (by cases pt <;> decide +kernel),
      live 27 1 (by cases pt <;> decide +kernel) hm,
      resident 27 1 (by cases pt <;> decide +kernel),
      absent 27 2 (by cases pt <;> decide +kernel),
      live 27 3 (by cases pt <;> decide +kernel) hm,
      resident 27 3 (by cases pt <;> decide +kernel),
      live 27 4 (by cases pt <;> decide +kernel) hm,
      resident 27 4 (by cases pt <;> decide +kernel),
      absent 27 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨absent 28 0 (by cases pt <;> decide +kernel),
      absent 28 1 (by cases pt <;> decide +kernel),
      live 28 2 (by cases pt <;> decide +kernel) hm,
      resident 28 2 (by cases pt <;> decide +kernel),
      live 28 3 (by cases pt <;> decide +kernel) hm,
      resident 28 3 (by cases pt <;> decide +kernel),
      live 28 4 (by cases pt <;> decide +kernel) hm,
      resident 28 4 (by cases pt <;> decide +kernel),
      absent 28 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨absent 30 0 (by cases pt <;> decide +kernel),
      live 30 1 (by cases pt <;> decide +kernel) hm,
      resident 30 1 (by cases pt <;> decide +kernel),
      live 30 2 (by cases pt <;> decide +kernel) hm,
      resident 30 2 (by cases pt <;> decide +kernel),
      live 30 3 (by cases pt <;> decide +kernel) hm,
      resident 30 3 (by cases pt <;> decide +kernel),
      live 30 4 (by cases pt <;> decide +kernel) hm,
      resident 30 4 (by cases pt <;> decide +kernel),
      absent 30 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨absent 34 0 (by cases pt <;> decide +kernel),
      live 34 1 (by cases pt <;> decide +kernel) hm,
      resident 34 1 (by cases pt <;> decide +kernel),
      absent 34 2 (by cases pt <;> decide +kernel),
      absent 34 3 (by cases pt <;> decide +kernel),
      absent 34 4 (by cases pt <;> decide +kernel),
      live 34 5 (by cases pt <;> decide +kernel) hm,
      resident 34 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨live 35 0 (by cases pt <;> decide +kernel) hm,
      resident 35 0 (by cases pt <;> decide +kernel),
      live 35 1 (by cases pt <;> decide +kernel) hm,
      resident 35 1 (by cases pt <;> decide +kernel),
      absent 35 2 (by cases pt <;> decide +kernel),
      absent 35 3 (by cases pt <;> decide +kernel),
      absent 35 4 (by cases pt <;> decide +kernel),
      live 35 5 (by cases pt <;> decide +kernel) hm,
      resident 35 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨live 49 0 (by cases pt <;> decide +kernel) hm,
      resident 49 0 (by cases pt <;> decide +kernel),
      absent 49 1 (by cases pt <;> decide +kernel),
      absent 49 2 (by cases pt <;> decide +kernel),
      absent 49 3 (by cases pt <;> decide +kernel),
      live 49 4 (by cases pt <;> decide +kernel) hm,
      resident 49 4 (by cases pt <;> decide +kernel),
      live 49 5 (by cases pt <;> decide +kernel) hm,
      resident 49 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨absent 50 0 (by cases pt <;> decide +kernel),
      live 50 1 (by cases pt <;> decide +kernel) hm,
      resident 50 1 (by cases pt <;> decide +kernel),
      absent 50 2 (by cases pt <;> decide +kernel),
      absent 50 3 (by cases pt <;> decide +kernel),
      live 50 4 (by cases pt <;> decide +kernel) hm,
      resident 50 4 (by cases pt <;> decide +kernel),
      live 50 5 (by cases pt <;> decide +kernel) hm,
      resident 50 5 (by cases pt <;> decide +kernel)⟩
  · intro hm
    exact ⟨absent 60 0 (by cases pt <;> decide +kernel),
      absent 60 1 (by cases pt <;> decide +kernel),
      live 60 2 (by cases pt <;> decide +kernel) hm,
      resident 60 2 (by cases pt <;> decide +kernel),
      live 60 3 (by cases pt <;> decide +kernel) hm,
      resident 60 3 (by cases pt <;> decide +kernel),
      live 60 4 (by cases pt <;> decide +kernel) hm,
      resident 60 4 (by cases pt <;> decide +kernel),
      live 60 5 (by cases pt <;> decide +kernel) hm,
      resident 60 5 (by cases pt <;> decide +kernel)⟩
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 25 27 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 25 → label pt i ∉ slot pt 27 →
          False := by cases pt <;> decide +kernel
      exact (whereAt i hs ht).elim
    · have whereAt : ∀ i, label pt i ∈ slot pt 27 → label pt i ∉ slot pt 25 →
          i = 1 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact h
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 28 30 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 28 → label pt i ∉ slot pt 30 →
          False := by cases pt <;> decide +kernel
      exact (whereAt i hs ht).elim
    · have whereAt : ∀ i, label pt i ∈ slot pt 30 → label pt i ∉ slot pt 28 →
          i = 1 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact h
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 49 50 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 49 → label pt i ∉ slot pt 50 →
          i = 0 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inr h
    · have whereAt : ∀ i, label pt i ∈ slot pt 50 → label pt i ∉ slot pt 49 →
          i = 1 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inl h
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 49 35 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 49 → label pt i ∉ slot pt 35 →
          i = 4 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inr h
    · have whereAt : ∀ i, label pt i ∈ slot pt 35 → label pt i ∉ slot pt 49 →
          i = 1 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inl h
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 34 50 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 34 → label pt i ∉ slot pt 50 →
          False := by cases pt <;> decide +kernel
      exact (whereAt i hs ht).elim
    · have whereAt : ∀ i, label pt i ∈ slot pt 50 → label pt i ∉ slot pt 34 →
          i = 4 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact h
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 50 60 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 50 → label pt i ∉ slot pt 60 →
          i = 1 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inl h
    · have whereAt : ∀ i, label pt i ∈ slot pt 60 → label pt i ∉ slot pt 50 →
          i = 2 ∨ i = 3 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl | rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 35 50 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 35 → label pt i ∉ slot pt 50 →
          i = 0 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inl h
    · have whereAt : ∀ i, label pt i ∈ slot pt 50 → label pt i ∉ slot pt 35 →
          i = 4 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inr h
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 34 60 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 34 → label pt i ∉ slot pt 60 →
          i = 1 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact Or.inl h
    · have whereAt : ∀ i, label pt i ∈ slot pt 60 → label pt i ∉ slot pt 34 →
          i = 2 ∨ i = 3 ∨ i = 4 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl | rfl | rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · intro hm hn
    obtain ⟨i,hi⟩ := pair 28 60 hm hn (by cases pt <;> decide +kernel)
    rcases hi with ⟨hs,ht,h⟩ | ⟨hs,ht,h⟩
    · have whereAt : ∀ i, label pt i ∈ slot pt 28 → label pt i ∉ slot pt 60 →
          False := by cases pt <;> decide +kernel
      exact (whereAt i hs ht).elim
    · have whereAt : ∀ i, label pt i ∈ slot pt 60 → label pt i ∉ slot pt 28 →
          i = 5 := by cases pt <;> decide +kernel
      rcases whereAt i hs ht with rfl
      exact h

open Lean Elab Command in
run_cmd do
  for decl in #[``competing, ``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
