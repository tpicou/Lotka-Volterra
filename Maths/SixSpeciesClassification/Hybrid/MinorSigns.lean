import Maths.SixSpeciesClassification.Hybrid.MinorFaces

/-! Determinants of ordered six-column selections from [I | -B | r].
A certificate need only supply a column permutation to a nondecreasing
tuple. The sign follows from the inversion count of the original tuple.
Duplicate labels force zero in either order, and a determinant with
distinct labels may also vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorSigns
open Maths.Counterexample
open Function
open WallMinors (Square col unitVec)
noncomputable section

abbrev Columns := Species → Fin 13

def source (B : Interaction) (r : State) (j : Fin 13) : State :=
  Fin.lastCases r (MinorFaces.source B) j

def unitCode (j : Species) : Fin 13 := (⟨j.val,by omega⟩ : Fin 12).castSucc

def interactionCode (j : Species) : Fin 13 :=
  (⟨j.val + 6,by omega⟩ : Fin 12).castSucc

theorem source_unit (B : Interaction) (r : State) (j : Species) :
    source B r (unitCode j) = unitVec j := by
  rw [unitCode,source,Fin.lastCases_castSucc,MinorFaces.source]
  simp

theorem source_interaction (B : Interaction) (r : State) (j : Species) :
    source B r (interactionCode j) = col (-B) j := by
  rw [interactionCode,source,Fin.lastCases_castSucc,MinorFaces.source]
  simp

theorem source_rhs (B : Interaction) (r : State) : source B r 12 = r := by
  change source B r (Fin.last 12) = r
  rw [source,Fin.lastCases_last]

def matrix (B : Interaction) (r : State) (c : Columns) : Square :=
  fun i j => source B r (c j) i

def value (B : Interaction) (r : State) (c : Columns) : ℝ :=
  (matrix B r c).det

/-- No injectivity hypothesis on the selection itself. -/
theorem permute (B : Interaction) (r : State) (c : Columns) (σ : Equiv.Perm Species) :
    value B r (c ∘ σ) = Equiv.Perm.sign σ * value B r c :=
  Matrix.det_permute' σ (matrix B r c)

theorem repeated (B : Interaction) (r : State) (c : Columns) {i j : Species}
    (ne : i ≠ j) (eq : c i = c j) : value B r c = 0 := by
  apply Matrix.det_zero_of_column_eq ne
  intro k
  change source B r (c i) k = source B r (c j) k
  rw [eq]

theorem repeated_of_not_injective (B : Interaction) (r : State) (c : Columns)
    (bad : ¬ Injective c) : value B r c = 0 := by
  by_contra nonzero
  apply bad
  intro i j same
  by_contra ne
  exact nonzero (repeated B r c ne same)

/-- For each pair of positions, count the strictly decreasing entries.
In the indexing used by Mathlib, p.2 is the earlier position. -/
def inversions (c : Columns) : ℕ :=
  ((Equiv.Perm.finPairsLT 6).filter fun p => c p.1 < c p.2).card

theorem sign_eq_aux (σ : Equiv.Perm Species) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [map_one,Equiv.Perm.signAux_one]
  | swap_mul σ i j ne ih =>
    rw [map_mul,Equiv.Perm.sign_swap ne,ih,Equiv.Perm.signAux_mul,Equiv.Perm.signAux_swap ne]

theorem sign_eq_pow (c d : Columns) (σ : Equiv.Perm Species)
    (arranged : c = d ∘ σ) (ordered : StrictMono d) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ inversions c := by
  rw [sign_eq_aux,Equiv.Perm.signAux,inversions,← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  have diff := σ.injective.ne (Equiv.Perm.mem_finPairsLT.mp hp).ne'
  have test : σ p.1 ≤ σ p.2 ↔ c p.1 < c p.2 := by
    rw [arranged,Function.comp_apply,Function.comp_apply,ordered.lt_iff_lt]
    exact ⟨fun h => h.lt_of_ne diff,fun h => h.le⟩
  simp only [test]

/-- When labels repeat the two determinants vanish. Otherwise the
permutation sign is the parity of the 15 possible inversions. -/
theorem sorted (B : Interaction) (r : State) (c d : Columns) (σ : Equiv.Perm Species)
    (arranged : c = d ∘ σ) (ordered : Monotone d) :
    value B r c = (-1 : ℝ) ^ inversions c * value B r d := by
  have det : value B r c = Equiv.Perm.sign σ * value B r d := by
    rw [arranged,permute]
  rw [det]
  by_cases inj : Injective d
  · rw [sign_eq_pow c d σ arranged (ordered.strictMono_of_injective inj)]
    simp [Units.val_pow_eq_pow_val]
  · rw [repeated_of_not_injective B r d inj,mul_zero,mul_zero]

/-- A witness can use six positions with no dependent permutation data. -/
theorem sorted_positions (B : Interaction) (r : State) (c d : Columns)
    (p : Species → Species) (inj : Injective p) (arranged : ∀ j, c j = d (p j))
    (ordered : Monotone d) :
    value B r c = (-1 : ℝ) ^ inversions c * value B r d :=
  sorted B r c d (Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj))
    (funext arranged) ordered

/-- In the identity determinant an arbitrary replacement vector gives
the coordinate indexed by the replaced column. -/
theorem identity_update (v : State) (k : Species) :
    ((1 : Square).updateCol k v).det = v k := by
  rw [← Matrix.cramer_apply,Matrix.cramer_one]
  rfl

theorem identity_column (M : Square) (k j : Species) :
    ((1 : Square).updateCol k (col M j)).det = M k j :=
  identity_update _ _

theorem matrix_units (B : Interaction) (r : State) : matrix B r unitCode = 1 := by
  ext i j
  change source B r (unitCode j) i = _
  rw [source_unit]
  rfl

theorem matrix_update (B : Interaction) (r : State) (c : Columns)
    (k : Species) (j : Fin 13) :
    matrix B r (Function.update c k j) = (matrix B r c).updateCol k (source B r j) := by
  ext i u
  by_cases eq : u = k
  · subst u
    simp [matrix]
  · simp [matrix,eq]

theorem value_identity_update (B : Interaction) (r : State) (k : Species) (j : Fin 13) :
    value B r (Function.update unitCode k j) = source B r j k := by
  rw [value,matrix_update,matrix_units,identity_update]

theorem entry (B : Interaction) (r : State) (k j : Species) :
    value B r (Function.update unitCode k (interactionCode j)) = -B k j := by
  rw [value_identity_update,source_interaction]
  rfl

theorem rhs_entry (B : Interaction) (r : State) (k : Species) :
    value B r (Function.update unitCode k 12) = r k := by
  rw [value_identity_update,source_rhs]

def frameColumns (a : MinorFaces.Frame) (j : Fin 13) : Columns :=
  fun u => Fin.lastCases j (fun k => (a.1 k).castSucc) u

/-- Appending one column to the five-column frame gives the exact
functional used by the wall and incidence comparisons. -/
theorem frame_value (B : Interaction) (r : State) (a : MinorFaces.Frame) (j : Fin 13) :
    MinorFaces.L B a (source B r j) = MinorFaces.sign a * value B r (frameColumns a j) := by
  have eq : (MinorFaces.base B a).updateCol 5 (source B r j) =
      matrix B r (frameColumns a j) := by
    ext i u
    refine Fin.lastCases ?_ (fun k => ?_) u
    · rw [show (5 : Species) = Fin.last 5 by rfl,Matrix.updateCol_self]
      simp only [matrix,frameColumns,Fin.lastCases_last]
    · have diff : k.castSucc ≠ (5 : Species) := Fin.castSucc_ne_last k
      rw [Matrix.updateCol_ne diff]
      simp only [matrix,frameColumns,MinorFaces.base,source,Fin.lastCases_castSucc]
  rw [MinorFaces.L,WallMinors.determinant,eq]
  rfl

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``source_unit, ``source_interaction, ``source_rhs, ``permute, ``repeated, ``repeated_of_not_injective, ``sign_eq_aux, ``sign_eq_pow, ``sorted, ``sorted_positions, ``identity_update, ``identity_column, ``matrix_units, ``matrix_update, ``value_identity_update, ``entry, ``rhs_entry, ``frame_value] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorSigns
