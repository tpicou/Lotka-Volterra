import Maths.SixSpeciesClassification.Hybrid.Permanence
import Maths.SixSpeciesClassification.AdmissibleSign

/-! Two comparisons of formal resident solutions. The smaller face
need not be feasible. A pair of physical faces that exchange just one
species in each direction cannot block both exchanges. -/
namespace Maths.SixSpeciesClassification.Hybrid.Four
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_resident_of_principal)
noncomputable section

def eligible (B : Interaction) (r : State) (P : Face) : Face :=
  Finset.univ.filter fun i => i ∉ P ∧ 0 < rate B r P i

theorem mem_eligible (B : Interaction) (r : State) (P : Face) (i : Species) :
    i ∈ eligible B r P ↔ i ∉ P ∧ 0 < rate B r P i := by simp [eligible]

theorem diff_rates (B : Interaction) (r x y : State) (i : Species) :
    (∑ j, B i j * (x j - y j)) = perCapita B r x i - perCapita B r y i := by
  simp only [mul_sub, Finset.sum_sub_distrib,perCapita]
  ring

variable {B : Interaction} (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
include hn ha

theorem sign_compare (r x y : State) (ne : x ≠ y) :
    ∃ i, (x i - y i) * (perCapita B r x i - perCapita B r y i) < 0 := by
  obtain ⟨i,neg⟩ := admissible_sign_property hn ha (x - y) (sub_ne_zero.mpr ne)
  refine ⟨i,?_⟩
  rw [← diff_rates B r x y]
  exact neg

/-- An infeasible inner face is permitted here. -/
theorem eligible_in (r : State) (P S : Face) (lt : P ⊂ S) (fs : feasible B r S) :
    ∃ i ∈ S, i ∈ eligible B r P := by
  obtain ⟨j,js,jp⟩ := Finset.exists_of_ssubset lt
  have ne : formalFace B r S ≠ formalFace B r P := by
    intro eq
    have h := fs j js
    rw [eq,formalFace_absent B r P j jp] at h
    exact (lt_irrefl _ h)
  obtain ⟨i,neg⟩ := sign_compare hn ha r _ _ ne
  have res (T : Face) (hit : i ∈ T) : perCapita B r (formalFace B r T) i = 0 :=
    formalFace_resident_of_principal B r (principal_of_admissible hn ha) T i hit
  have inside : i ∈ S := by
    by_contra miss
    rw [formalFace_absent B r S i miss,formalFace_absent B r P i (fun h => miss (lt.1 h)),
      sub_self,zero_mul] at neg
    exact lt_irrefl _ neg
  rw [res S inside] at neg
  have outside : i ∉ P := by
    intro h
    rw [res P h,sub_self,mul_zero] at neg
    exact lt_irrefl _ neg
  refine ⟨i,inside,(mem_eligible B r P i).mpr ⟨outside,?_⟩⟩
  rw [formalFace_absent B r P i outside,sub_zero] at neg
  exact lt_of_not_ge fun h => neg.not_ge
    (mul_nonneg (fs i inside).le (sub_nonneg.mpr h))

/-- Physical support with j and k as its only active coordinates in D. -/
def PairBlock (B : Interaction) (r : State) (D : Face) (i j k : Species) : Prop :=
  ∃ S : Face, (∀ l, l ∈ S ↔ l ∉ D ∨ l = j ∨ l = k) ∧ feasible B r S ∧ rate B r S i ≤ 0

theorem pair_incompatible (r : State) {D : Face} {i j k : Species}
    (hi : i ∈ D) (hj : j ∈ D) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (one : PairBlock B r D i j k) (two : PairBlock B r D j i k) : False := by
  obtain ⟨S,hs,fs,si⟩ := one
  obtain ⟨T,ht,ft,tj⟩ := two
  have sm : i ∉ S := by simp [hs,hi,ij,ik]
  have tm : j ∉ T := by simp [ht,hj,Ne.symm ij,jk]
  have sh : j ∈ S := (hs j).mpr (Or.inr (Or.inl rfl))
  have th : i ∈ T := (ht i).mpr (Or.inr (Or.inl rfl))
  have res (V : Face) (l : Species) (hit : l ∈ V) : perCapita B r (formalFace B r V) l = 0 :=
    formalFace_resident_of_principal B r (principal_of_admissible hn ha) V l hit
  have ne : formalFace B r S ≠ formalFace B r T := by
    intro eq
    have h := fs j sh
    rw [eq,formalFace_absent B r T j tm] at h
    exact lt_irrefl _ h
  obtain ⟨l,neg⟩ := sign_compare hn ha r _ _ ne
  apply neg.not_ge
  by_cases li : l = i
  · subst l
    rw [formalFace_absent B r S i sm,res T i th]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ft i th).le) (sub_nonpos.mpr si)
  by_cases lj : l = j
  · subst l
    rw [formalFace_absent B r T j tm,res S j sh]
    exact mul_nonneg (sub_nonneg.mpr (fs j sh).le) (sub_nonneg.mpr tj)
  have same : l ∈ S ↔ l ∈ T := by simp [hs,ht,li,lj]
  by_cases mem : l ∈ S
  · rw [res S l mem,res T l (same.mp mem),sub_self,mul_zero]
  · rw [formalFace_absent B r S l mem,formalFace_absent B r T l (mt same.mpr mem),
      sub_self,zero_mul]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``eligible_in, ``pair_incompatible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Four
