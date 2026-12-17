import Maths.SixSpeciesClassification.Hybrid.Permanence
import Mathlib.Tactic.FinCases

/-! Consequences of the sign condition used for the direct four-species
argument. Rows are targets. An incoming off-diagonal negative edge
cannot be followed around a simple cycle by another negative edge. -/
namespace Maths.SixSpeciesClassification.Hybrid.Four
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)

def Cross (a b : ℝ) : Prop := (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

theorem Cross.left {a b : ℝ} (h : Cross a b) : a ≠ 0 :=
  Or.elim h (fun z => z.1.ne) (fun z => z.1.ne')

theorem Cross.right {a b : ℝ} (h : Cross a b) : b ≠ 0 :=
  Or.elim h (fun z => z.2.ne') (fun z => z.2.ne)

theorem Cross.not_both {a b : ℝ} (h : Cross a b) (pa : 0 < a) (pb : 0 < b) : False :=
  Or.elim h (fun z => z.1.not_gt pa) (fun z => z.2.not_gt pb)

variable {B : Interaction} (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
include hn ha

private theorem rest_positive {d : ℕ} (v : Fin (d+1) → Species) (inj : Function.Injective v)
    (edges : ∀ m, v m ≠ v (finRotate _ m) ∧ B (v (finRotate _ m)) (v m) ≠ 0)
    (first : B (v (finRotate _ 0)) (v 0) < 0) :
    ∀ m, m ≠ 0 → 0 < B (v (finRotate _ m)) (v m) := by
  have orbit (i j : Fin (d+1)) : ∃ n : ℕ, (finRotate _)^[n] i = j := by
    refine ⟨(j-i).val,?_⟩
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    abel
  obtain ⟨_,_,unique⟩ := ha ⟨v,inj⟩ (finRotate _) orbit edges
  intro m ne
  rcases lt_or_gt_of_ne (edges m).2 with neg | pos
  · exact (ne ((unique _ neg).trans (unique _ first).symm)).elim
  · exact pos

theorem two {i j : Species} (ij : i ≠ j) (neg : B i j < 0) (back : B j i < 0) : False := by
  let v : Fin 2 → Species := ![j,i]
  have inj : Function.Injective v := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [v,ij,Ne.symm ij]
  have edges : ∀ m, v m ≠ v (finRotate _ m) ∧ B (v (finRotate _ m)) (v m) ≠ 0 := by
    intro m
    fin_cases m
    · exact ⟨Ne.symm ij,neg.ne⟩
    · exact ⟨ij,back.ne⟩
  exact back.not_gt (rest_positive hn ha (d := 1) v inj edges neg 1 (by decide))

theorem three {i j k : Species} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (neg : B i j < 0) (next : B j k ≠ 0) (last : B k i ≠ 0) :
    0 < B j k ∧ 0 < B k i := by
  let v : Fin 3 → Species := ![j,i,k]
  have inj : Function.Injective v := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [v,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
  have edges : ∀ m, v m ≠ v (finRotate _ m) ∧ B (v (finRotate _ m)) (v m) ≠ 0 := by
    intro m
    fin_cases m
    · exact ⟨Ne.symm ij,neg.ne⟩
    · exact ⟨ik,last⟩
    · exact ⟨Ne.symm jk,next⟩
  have rest := rest_positive hn ha (d := 2) v inj edges neg
  exact ⟨rest 2 (by decide),rest 1 (by decide)⟩

theorem four {i j k l : Species} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (neg : B i j < 0) (next : B j k ≠ 0) (third : B k l ≠ 0) (last : B l i ≠ 0) :
    0 < B j k ∧ 0 < B k l ∧ 0 < B l i := by
  let v : Fin 4 → Species := ![j,i,l,k]
  have inj : Function.Injective v := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [v,ij,ik,il,jk,jl,kl,Ne.symm ij,Ne.symm ik,Ne.symm il,Ne.symm jk,Ne.symm jl,Ne.symm kl]
  have edges : ∀ m, v m ≠ v (finRotate _ m) ∧ B (v (finRotate _ m)) (v m) ≠ 0 := by
    intro m
    fin_cases m
    · exact ⟨Ne.symm ij,neg.ne⟩
    · exact ⟨il,last⟩
    · exact ⟨Ne.symm kl,third⟩
    · exact ⟨Ne.symm jk,next⟩
  have rest := rest_positive hn ha (d := 3) v inj edges neg
  exact ⟨rest 3 (by decide),rest 2 (by decide),rest 1 (by decide)⟩

/-- At least one eligible species has no negative input from any other
eligible species. Otherwise following such inputs gives an all-negative
simple cycle. -/
theorem negative_source (G : Face) (ne : G.Nonempty) :
    ∃ i ∈ G, ∀ j ∈ G, i ≠ j → 0 ≤ B i j := by
  classical
  by_contra! none
  obtain ⟨a,haG⟩ := ne
  have pred (i : G) : ∃ j : G, i.val ≠ j.val ∧ B i.val j.val < 0 := by
    obtain ⟨j,hj,diff,neg⟩ := none i.val i.property
    exact ⟨⟨j,hj⟩,diff,neg⟩
  choose back hb using pred
  let w (n : ℕ) : G := back^[n] ⟨a,haG⟩
  let x (k : ℕ) := (w (6-k)).val
  have step (k : ℕ) (hk : k < 6) :
      x (k+1) ≠ x k ∧ B (x (k+1)) (x k) < 0 := by
    change (w (6-(k+1))).val ≠ (w (6-k)).val ∧ B (w (6-(k+1))).val (w (6-k)).val < 0
    rw [show 6-k = 6-(k+1)+1 by omega]
    simpa [w,Function.iterate_succ_apply'] using hb (w (6-(k+1)))
  obtain ⟨d,v,walk⟩ := cycle_of_six_steps (fun i j => i ≠ j ∧ B i j < 0) x step
  have orbit (i j : Fin (d+1)) : ∃ n : ℕ, (finRotate _)^[n] i = j := by
    refine ⟨(j-i).val,?_⟩
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    abel
  obtain ⟨i,_,unique⟩ := ha v (finRotate _) orbit (fun j => ⟨(walk j).1.symm,(walk j).2.ne⟩)
  exact (walk i).1 (congrArg v (unique _ (walk (finRotate _ i)).2))

open Lean Elab Command in
run_cmd do
  for decl in #[``two, ``three, ``four, ``negative_source] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Four
