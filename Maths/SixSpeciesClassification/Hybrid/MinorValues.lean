import Maths.SixSpeciesClassification.Hybrid.MinorSigns

/-! Exact sign and incidence links for the determinant clauses.
All identities in this file allow repeated labels and zero determinants.
A strict sign test deliberately returns false in both directions at zero. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorSigns
open Maths.Counterexample
open scoped Matrix
open WallMinors (col)
open ProfileAUVWBasis (basis basis_det_pos)
noncomputable section

/-- The second literal denotes strict negativity. It is not the negation
of the first literal because a zero supports neither. -/
def strict (x : ℝ) (negative : Bool) : Prop := if negative then x < 0 else 0 < x

def flip (c : Columns) : Bool := decide (inversions c % 2 = 1)

theorem strict_zero (negative : Bool) : ¬ strict 0 negative := by
  cases negative <;> simp [strict]

theorem strict_exclusive (x : ℝ) : ¬ (strict x false ∧ strict x true) :=
  fun h => (show 0 < x from h.1).not_gt h.2

theorem strict_reverse (x : ℝ) (negative : Bool) :
    strict (-x) negative ↔ strict x (!negative) := by
  cases negative <;> simp [strict]

theorem parity (n : ℕ) : (-1:ℝ)^n = if n % 2 = 1 then -1 else 1 := by
  calc
    _ = (-1:ℝ)^(n % 2 + 2 * (n / 2)) :=
      congrArg (fun k : ℕ => (-1:ℝ)^k) (Nat.mod_add_div n 2).symm
    _ = _ := by
      rw [pow_add,pow_mul]
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> norm_num [h]

theorem sorted_strict (B : Interaction) (r : State) (c d : Columns)
    (p : Species → Species) (inj : Function.Injective p) (arranged : ∀ j, c j = d (p j))
    (ordered : Monotone d) (negative : Bool) :
    strict (value B r c) negative ↔
      strict (value B r d) (if flip c then !negative else negative) := by
  rw [sorted_positions B r c d p inj arranged ordered,parity]
  by_cases odd : inversions c % 2 = 1
  · simp [flip,odd,strict_reverse]
  · simp [flip,odd]

theorem repeated_strict (B : Interaction) (r : State) (c : Columns) {i j : Species}
    (ne : i ≠ j) (eq : c i = c j) (negative : Bool) : ¬ strict (value B r c) negative := by
  rw [repeated B r c ne eq]
  exact strict_zero negative

/-- Ordered columns for a principal system and its Cramer numerator. -/
def basisColumns (S : Face) : Columns :=
  fun j => if j ∈ S then interactionCode j else unitCode j

theorem basis_matrix (B : Interaction) (r : State) (S : Face) :
    matrix B r (basisColumns S) = basis (-B) (fun j => decide (j ∈ S)) := by
  ext i j
  change source B r (basisColumns S j) i = _
  by_cases h : j ∈ S
  · simp [basisColumns,h,source_interaction,col,basis]
  · simp [basisColumns,h,source_unit,WallMinors.unitVec,col,basis,Matrix.one_apply]

theorem principal_value (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) :
    0 < value B r (basisColumns S) := by
  rw [value,basis_matrix]
  exact basis_det_pos (-B) principal _

theorem numerator_value (B : Interaction) (r : State) (S : Face) (j : Species) :
    value B r (Function.update (basisColumns S) j 12) = numerator B r S j := by
  rw [value,matrix_update,basis_matrix,source_rhs,numerator,Matrix.cramer_apply]

theorem numerator_erase (B : Interaction) (r : State) (S : Face) (j : Species) :
    value B r (Function.update (basisColumns S) j 12) =
      value B r (Function.update (basisColumns (S.erase j)) j 12) := by
  have same : Function.update (basisColumns S) j 12 =
      Function.update (basisColumns (S.erase j)) j 12 := by
    funext i
    by_cases ne : i = j
    · subst i
      simp
    · simp [basisColumns,Finset.mem_erase,ne]
  rw [same]

/-- Formal feasibility of a support is read from strictly positive
resident determinant values. -/
theorem feasible_iff (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) :
    feasible B r S ↔ ∀ j ∈ S, 0 < value B r (Function.update (basisColumns S) j 12) := by
  rw [feasible_iff_numerator B r principal]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [numerator_erase B r S j,numerator_value]

/-- Both invasion literals, including the possibility that neither holds. -/
theorem rate_strict (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face)
    (j : Species) (missing : j ∉ S) (negative : Bool) :
    strict (rate B r S j) negative ↔
    strict (value B r (Function.update (basisColumns S) j 12)) negative := by
  rw [numerator_value]
  cases negative
  · exact rate_pos_iff_numerator B r principal S j missing
  · exact rate_neg_iff_numerator B r principal S j missing

/-- A comparison frame may include the growth vector itself. -/
abbrev Five := Fin 5 → Fin 13

def appendColumn (H : Five) (j : Fin 13) : Columns :=
  fun u => Fin.lastCases j H u

theorem append_update (H : Five) (j : Fin 13) :
    Function.update (appendColumn H 0) 5 j = appendColumn H j := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [show (5 : Species) = Fin.last 5 by rfl,Function.update_self]
    simp only [appendColumn,Fin.lastCases_last]
  · have ne : k.castSucc ≠ (5 : Species) := Fin.castSucc_ne_last k
    rw [Function.update_of_ne ne]
    simp only [appendColumn,Fin.lastCases_castSucc]

theorem append_value (B : Interaction) (r : State) (H : Five) (j : Fin 13) (d : ℝ) :
    WallMinors.value (matrix B r (appendColumn H 0)) d (source B r j) =
      d * value B r (appendColumn H j) := by
  rw [WallMinors.determinant,← matrix_update,append_update,value]

/-- Universal incidence identity. The six-column matrix may be singular.
Multiplying by its determinant avoids division and any feasibility premise. -/
theorem incidence (B : Interaction) (r : State) (H : Five) (c : Columns) (j : Fin 13) :
    (∑ i, value B r (appendColumn H (c i)) * value B r (Function.update c i j)) =
      value B r (appendColumn H j) * value B r c := by
  let A := matrix B r (appendColumn H 0)
  let X := matrix B r c
  let y := source B r j
  let L := WallMinors.value A 1
  have append (u : Fin 13) : L (source B r u) = value B r (appendColumn H u) := by
    rw [show L (source B r u) = _ from append_value B r H u 1,one_mul]
  have update (i : Species) : X.cramer y i = value B r (Function.update c i j) := by
    rw [Matrix.cramer_apply,value,matrix_update]
  calc
    _ = ∑ i, L (col X i) * X.cramer y i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [update,show col X i = source B r (c i) by rfl,append]
    _ = L (X *ᵥ X.cramer y) := (WallMinors.linear_combination A 1 X (X.cramer y)).symm
    _ = L (X.det • y) := by rw [Matrix.mulVec_cramer]
    _ = L y * X.det := by
      simp only [L,WallMinors.value,map_smul,Pi.smul_apply,smul_eq_mul,one_mul]
      exact mul_comm _ _
    _ = _ := by rw [show L y = _ from append j]; rfl

/-- Applying an arbitrary five-column functional to a single column of -B. -/
theorem column_incidence (B : Interaction) (r : State) (H : Five) (j : Species) :
    (∑ i, value B r (appendColumn H (unitCode i)) * (-B i j)) =
      value B r (appendColumn H (interactionCode j)) := by
  have h := incidence B r H unitCode (interactionCode j)
  simp only [entry] at h
  have one : value B r unitCode = 1 := by rw [value,matrix_units,Matrix.det_one]
  rwa [one,mul_one] at h

/-- Applying the same functional to a formal resident system. -/
theorem face_incidence (B : Interaction) (r : State) (H : Five) (S : Face) :
    (∑ i, value B r (appendColumn H (basisColumns S i)) * numerator B r S i) =
      value B r (appendColumn H 12) * value B r (basisColumns S) := by
  simpa only [numerator_value] using incidence B r H (basisColumns S) 12

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``strict_zero, ``strict_exclusive, ``strict_reverse, ``parity, ``sorted_strict, ``repeated_strict, ``basis_matrix, ``principal_value, ``numerator_value, ``numerator_erase, ``feasible_iff, ``rate_strict, ``append_update, ``append_value, ``incidence, ``column_incidence, ``face_incidence] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorSigns
