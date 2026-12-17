import Maths.SixSpeciesClassification.TwoLossProfile
import Maths.SixSpeciesClassification.TwoLossRealization

/-! Choose all five rows of multipliers at once. Four rows use just
one source. The remaining row uses the two-source deletion identity.
The two auxiliary slots receive positive prices but need no multipliers. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open PrincipalGrowth

private structure GroupRow (M : Square 6) (p : Fin 6 → ℝ) (g : Fin 5) (u : Fin 6 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  nonzero : ∃ i, 0 < u i
  support : ∀ i, 0 < u i → ∃ t, Loss g t ∧ up t = i
  source : ∀ t, Loss g t → (∑ i, u i * M⁻¹ i (up t)) = p (up t)
  target : ∀ t, Gain g t → (∑ i, u i * M⁻¹ i (up t)) ≤ p (up t)

variable {M : Square 6} {p : Fin 6 → ℝ}

private theorem singleton_row (principal : PrincipalPositive 6 M) (hp : ∀ t, 0 < p t)
    (edges : ∀ i j, E i j → p (up i) * ordinary M i j ≤ p (up j)) (i : Fin 4) :
    ∃ u, GroupRow M p i.castSucc u := by
  have ha := diag_pos M principal (up i)
  let u (t : Fin 6) := if t = up i then p (up i) / M⁻¹ (up i) (up i) else 0
  have pos := div_pos (hp (up i)) ha
  have row (t : Fin 4) : (∑ s, u s * M⁻¹ s (up t)) =
      p (up i) / M⁻¹ (up i) (up i) * M⁻¹ (up i) (up t) := by
    simp [u,ite_mul]
  have loss : ∀ i j : Fin 4, Loss i.castSucc j ↔ i = j := by decide
  have gain : ∀ i j : Fin 4, Gain i.castSucc j ↔ E i j := by decide
  refine ⟨u,?_,⟨up i,by simpa [u] using pos⟩,?_,?_,?_⟩
  · intro t
    unfold u
    split
    · exact pos.le
    · exact le_rfl
  · intro t ht
    by_cases same : t = up i
    · exact ⟨i,Or.inl rfl,same.symm⟩
    · simp [u,same] at ht
  · intro t ht
    cases (loss i t).mp ht
    rw [row,div_mul_cancel₀ _ ha.ne']
  · intro t ht
    rw [row,div_mul_eq_mul_div,mul_div_assoc]
    apply le_trans _ (edges i t ((gain i t).mp ht))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_left _ _) ha.le) (hp _).le

private theorem paired_row (principal : PrincipalPositive 6 M) (hp : ∀ t, 0 < p t)
    (edges : ∀ i j, E i j → p (up i) * ordinary M i j ≤ p (up j))
    (pair : beta M * p (up 0) + gamma M * p (up 3) < p (up 1)) :
    ∃ u, GroupRow M p 4 u := by
  obtain ⟨u,nn,nz,supp,left,right,strict⟩ :=
    two_source_weights M principal 0 3 1 (by decide) (by decide) (by decide)
      (hp 0) (hp 3) (edges 0 3 (by decide)) (edges 3 0 (by decide)) pair
  have loss : ∀ i : Fin 4, Loss 4 i ↔ i = 0 ∨ i = 3 := by decide
  have gain : ∀ i : Fin 4, Gain 4 i ↔ i = 1 := by decide
  refine ⟨u,nn,nz,?_,?_,?_⟩
  · intro t ht
    rcases supp t ht with rfl | rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  · intro t ht
    rcases (loss t).mp ht with rfl | rfl
    · exact left
    · exact right
  · intro t ht
    rw [(gain t).mp ht]
    exact strict.le

/-- Each of the five group types has a nonzero nonnegative multiplier
row supported on its losses. All rows compare against the same prices. -/
theorem Valid.multipliers {a b : Nat} (valid : Valid a b) (M : Square 6)
    (signs : WeakSigns a b M) (principal : PrincipalPositive 6 M) :
    ∃ p u, Multipliers up (fun i j => M⁻¹ i j) p u := by
  obtain ⟨v,hv,_,ordinaryEdges,joint⟩ := valid.potential M signs principal
  let p (k : Fin 6) := if h : k.val < 4 then v ⟨k.val,h⟩ else 1
  have positive (k) : 0 < p k := by
    unfold p
    split
    · exact hv _
    · exact zero_lt_one
  have price (i : Fin 4) : p (up i) = v i := by
    unfold p
    split
    · exact congrArg v (Fin.ext rfl)
    · rename_i h
      exact (h i.isLt).elim
  have edges (i j) (e : E i j) : p (up i) * ordinary M i j ≤ p (up j) := by
    rw [price,price]
    exact ordinaryEdges i j e
  have single (g : Fin 5) : ∃ u, GroupRow M p g u := by
    refine Fin.lastCases ?_ (singleton_row principal positive edges) g
    apply paired_row principal positive edges
    rwa [price,price,price]
  choose u good using single
  exact ⟨p,u,positive,fun g => (good g).nonneg,fun g => (good g).nonzero,
    fun g => (good g).support,fun g => (good g).source,fun g => (good g).target⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Multipliers.reindex, ``Valid.multipliers] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
