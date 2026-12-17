import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact algebra of the six-species Lotka–Volterra system. Indices start at zero.
The signs of the entries of the integer interaction matrix refer to *target* rows.
-/
namespace Maths.Counterexample

noncomputable section
open scoped BigOperators

abbrev State := Fin 6 → ℝ

def witnessA : Fin 6 → Fin 6 → ℤ :=
  ![![-1,1,2,0,0,0], ![-2,-2,0,12,0,0], ![-1,0,-1,0,0,0],
    ![0,0,0,-1,-24,0], ![0,0,0,0,-1,1], ![0,12,0,0,0,-1]]

def intrinsic : State := ![1,3,3,1,-3,1]

def growth (x : State) : State :=
  ![1-x 0+x 1+2*x 2, 3-2*x 0-2*x 1+12*x 3, 3-x 0-x 2,
    1-x 3-24*x 4, -3-x 4+x 5, 1+12*x 1-x 5]

def field (x : State) : State := fun i => x i * growth x i

theorem growth_matrix (x : State) (i : Fin 6) :
    growth x i = intrinsic i + ∑ j, (witnessA i j : ℝ) * x j := by
  fin_cases i <;> norm_num [growth, intrinsic, witnessA, Fin.sum_univ_succ] <;> ring

theorem negative_diagonal : ∀ i, witnessA i i < 0 := by decide

/-! A simple cycle starts with two distinct vertices and subsequently visits
fresh vertices before returning to its start. We carry the actual product of
the traversed entries and the count of negative entries. The depth bound is
used only by the checker: at a leaf it must prove that there is *no* possible
fresh successor. The resulting theorem quantifies over lists of any length. -/
private abbrev negEdge (a : ℤ) : ℕ := if a < 0 then 1 else 0

private abbrev closeCondition (s u : Fin 6) (p : ℤ) (n : ℕ) : Prop :=
  witnessA s u ≠ 0 → p * witnessA s u < 0 ∧ n + negEdge (witnessA s u) = 1

/-- On a return path with nonzero edges and distinct vertices, the cycle
product is negative and the number of negative factors equals one. The list
consists of the intermediate vertices still to be visited. -/
def cycleCondition (s u : Fin 6) (seen : List (Fin 6)) (p : ℤ) (n : ℕ) :
    List (Fin 6) → Prop
  | [] => closeCondition s u p n
  | v :: tail => v ∉ seen → witnessA v u ≠ 0 →
      cycleCondition s v (v :: seen) (p * witnessA v u) (n + negEdge (witnessA v u)) tail

private def walkCheck : ℕ → Fin 6 → Fin 6 → List (Fin 6) → ℤ → ℕ → Bool
  | 0, s, u, seen, p, n =>
      decide (closeCondition s u p n) &&
      decide (∀ v : Fin 6, v ∉ seen → witnessA v u ≠ 0 → False)
  | fuel + 1, s, u, seen, p, n =>
      decide (closeCondition s u p n) &&
      decide (∀ v : Fin 6, v ∉ seen → witnessA v u ≠ 0 →
        walkCheck fuel s v (v :: seen) (p * witnessA v u) (n + negEdge (witnessA v u)) = true)

private theorem walkCheck_sound (fuel : ℕ) (s u : Fin 6) (seen : List (Fin 6))
    (p : ℤ) (n : ℕ) (ok : walkCheck fuel s u seen p n = true) (tail : List (Fin 6)) :
    cycleCondition s u seen p n tail := by
  induction fuel generalizing u seen p n tail with
  | zero =>
    simp only [walkCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases tail with
    | nil => exact ok.1
    | cons v tail => exact fun hf he => (ok.2 v hf he).elim
  | succ fuel ih =>
    simp only [walkCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases tail with
    | nil => exact ok.1
    | cons v tail =>
      intro hf he
      exact ih _ _ _ _ (ok.2 v hf he) _

/-- (C1) and (C2) for every nonzero simple directed cycle. A cycle with a zero
matrix entry automatically has product zero and satisfies (C1). -/
theorem cycle_signs (s u : Fin 6) (h : s ≠ u) (he : witnessA u s ≠ 0)
    (tail : List (Fin 6)) :
    cycleCondition s u [u,s] (witnessA u s) (negEdge (witnessA u s)) tail := by
  have checked : ∀ a b : Fin 6, a ≠ b → witnessA b a ≠ 0 →
      walkCheck 4 a b [b,a] (witnessA b a) (negEdge (witnessA b a)) = true := by
    decide
  exact walkCheck_sound 4 s u _ _ _ (checked s u h he) tail

/-- The matrix entries encountered after visiting vertex u, ending with the
return edge to s. -/
def returnEntries (s u : Fin 6) : List (Fin 6) → List ℤ
  | [] => [witnessA s u]
  | v :: rest => witnessA v u :: returnEntries s v rest

def freshVertices (seen : List (Fin 6)) : List (Fin 6) → Prop
  | [] => True
  | v :: rest => v ∉ seen ∧ freshVertices (v :: seen) rest

def negativeFactors : List ℤ → ℕ
  | [] => 0
  | a :: rest => negEdge a + negativeFactors rest

private theorem cycle_product_aux (tail : List (Fin 6)) (s u : Fin 6)
    (seen : List (Fin 6)) (p : ℤ) (n : ℕ) (hs : freshVertices seen tail)
    (hc : cycleCondition s u seen p n tail) :
    p * (returnEntries s u tail).prod ≤ 0 ∧
    (p * (returnEntries s u tail).prod < 0 →
      n + negativeFactors (returnEntries s u tail) = 1) := by
  induction tail generalizing u seen p n with
  | nil =>
    by_cases hz : witnessA s u = 0
    · simp [returnEntries, hz]
    · obtain ⟨hlt, hcount⟩ := hc hz
      simpa [returnEntries, negativeFactors] using
        And.intro hlt.le (fun _ : p * witnessA s u < 0 => hcount)
  | cons v tail ih =>
    obtain ⟨hv, hf⟩ := hs
    by_cases hz : witnessA v u = 0
    · simp [returnEntries, hz]
    · simpa [returnEntries, negativeFactors, mul_assoc, Nat.add_assoc] using
        ih v (v :: seen) (p * witnessA v u) (n + negEdge (witnessA v u)) hf (hc hv hz)

/-- Literal product and count form of both cycle-sign conditions. The vertex
list starts at s, then visits u and tail, with no repeated vertices. -/
theorem cycle_product_and_count (s u : Fin 6) (tail : List (Fin 6))
    (h : s ≠ u) (hf : freshVertices [u,s] tail) :
    (witnessA u s :: returnEntries s u tail).prod ≤ 0 ∧
    ((witnessA u s :: returnEntries s u tail).prod < 0 →
      negativeFactors (witnessA u s :: returnEntries s u tail) = 1) := by
  by_cases hz : witnessA u s = 0
  · simp [hz]
  · simpa [negativeFactors] using
      cycle_product_aux tail s u [u,s] (witnessA u s) (negEdge (witnessA u s)) hf
        (cycle_signs s u h hz tail)

def interior : State :=
  ![24797/10376,1759/10376,6331/10376,1832/10376,356/10376,31484/10376]

theorem interior_pos (i : Fin 6) : 0 < interior i := by
  fin_cases i <;> norm_num [interior]

theorem interior_growth_zero (i : Fin 6) : growth interior i = 0 := by
  fin_cases i <;> norm_num [growth, interior]

theorem interior_equilibrium : field interior = 0 := by
  funext i
  simp [field, interior_growth_zero]

def cycleNode : Fin 4 → State :=
  ![![7/3,0,2/3,0,0,1], ![7/3,0,2/3,1,0,1],
    ![17/4,13/4,0,1,0,40], ![5/4,1/4,0,0,1,4]]

def cycleRates : Fin 4 → State :=
  ![![0,-5/3,0,1,-2,0], ![0,31/3,0,0,-2,0],
    ![0,0,-5/4,0,37,0], ![0,0,7/4,-23,0,0]]

theorem cycle_invasion_rates (k : Fin 4) : growth (cycleNode k) = cycleRates k := by
  funext i
  fin_cases k <;> fin_cases i <;> norm_num [growth, cycleNode, cycleRates]

theorem cycle_equilibria (k : Fin 4) : field (cycleNode k) = 0 := by
  funext i
  simp only [field, cycle_invasion_rates]
  fin_cases k <;> fin_cases i <;> norm_num [cycleNode, cycleRates]

def invader : Fin 4 → Fin 6 := ![3,1,4,2]

theorem cycle_invasion_sign (k : Fin 4) (i : Fin 6) :
    (0 < growth (cycleNode k) i ↔ i = invader k) ∧
    (growth (cycleNode k) i = 0 ↔ 0 < cycleNode k i) := by
  rw [cycle_invasion_rates]
  fin_cases k <;> fin_cases i <;> norm_num [cycleRates, cycleNode, invader]

def attractionWeight : State := ![-1,-17,-2620,-200,-88,-1]

theorem attractionWeight_neg (i : Fin 6) : attractionWeight i < 0 := by
  fin_cases i <;> norm_num [attractionWeight]

theorem characteristic_product (k : Fin 4) :
    (∑ i : Fin 6, growth (cycleNode k) i * attractionWeight i) =
      (![13/3,1/3,19,15] : Fin 4 → ℝ) k := by
  rw [cycle_invasion_rates]
  fin_cases k <;> norm_num [Fin.sum_univ_succ, attractionWeight, cycleRates]

theorem characteristicMargin (k : Fin 4) :
    (0 : ℝ) < ∑ i : Fin 6, growth (cycleNode k) i * attractionWeight i := by
  rw [characteristic_product]
  fin_cases k <;> norm_num

theorem hard_face_cancellation (x : State) (h : x 2 = 0) :
    144 * growth x 0 - 72 * growth x 1 + growth x 3 -
      24 * growth x 4 - 24 * growth x 5 = -23 - 865 * x 3 := by
  change 144*(1-x 0+x 1+2*x 2)-72*(3-2*x 0-2*x 1+12*x 3)+(1-x 3-24*x 4)-
    24*(-3-x 4+x 5)-24*(1+12*x 1-x 5) = _
  rw [h]
  ring

/-! Explicit coercivity estimates for the diagonal Lyapunov functions. The
division by 2000 is a convenient common lower bound for all three faces. -/
def weights1346 : State := ![1,0,2,1,0,1]
def weights12346 : State := ![1,1/2,2,36,0,1/144]
def weights12356 : State := ![1,1/2,2,0,1/144,1/144]

def dissipation (d y : State) : ℝ :=
  -(∑ i, d i * y i * (∑ j, (witnessA i j : ℝ) * y j))

def entropyDrift (d x z : State) : ℝ := ∑ i, d i * (x i - z i) * growth x i

theorem growth_sub (x z : State) (i : Fin 6) :
    growth x i - growth z i = ∑ j, (witnessA i j : ℝ) * (x j - z j) := by
  simp only [growth_matrix, mul_sub, Finset.sum_sub_distrib]
  ring

theorem entropyDrift_identity (d x z : State) :
    entropyDrift d x z =
      (∑ i, d i * (x i - z i) * growth z i) - dissipation d (x - z) := by
  unfold entropyDrift dissipation
  rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  rw [← growth_sub]
  ring

theorem vl_1346 (y : State) (h2 : y 1 = 0) (h5 : y 4 = 0) :
    (∑ i, y i ^ 2) / 2000 ≤ dissipation weights1346 y := by
  norm_num [dissipation, weights1346, witnessA, Fin.sum_univ_succ, h2, h5]
  nlinarith only [sq_nonneg (y 0), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 5)]

theorem vl_12346 (y : State) (h5 : y 4 = 0) :
    (∑ i, y i ^ 2) / 2000 ≤ dissipation weights12346 y := by
  norm_num [dissipation, weights12346, witnessA, Fin.sum_univ_succ, h5]
  nlinarith only [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3),
    sq_nonneg (y 5), sq_nonneg (y 3 - y 1 / 6), sq_nonneg (y 5 - 8*y 1)]

theorem vl_12356 (y : State) (h4 : y 3 = 0) :
    (∑ i, y i ^ 2) / 2000 ≤ dissipation weights12356 y := by
  norm_num [dissipation, weights12356, witnessA, Fin.sum_univ_succ, h4]
  nlinarith only [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 4),
    sq_nonneg (y 5), sq_nonneg (y 1 - y 5 / 12), sq_nonneg (y 4 - 3*y 5 / 4)]

private theorem drift_le_of_saturation (d x z : State)
    (hs : (∑ i, d i * (x i - z i) * growth z i) ≤ 0)
    (hd : (∑ i, (x - z) i ^ 2) / 2000 ≤ dissipation d (x - z)) :
    entropyDrift d x z ≤ -((∑ i, (x - z) i ^ 2) / 2000) := by
  rw [entropyDrift_identity]
  linarith

theorem drift_1346 (x : State) (h2 : x 1 = 0) (h5 : x 4 = 0) :
    entropyDrift weights1346 x (cycleNode 1) ≤
      -((∑ i, (x - cycleNode 1) i ^ 2) / 2000) := by
  apply drift_le_of_saturation
  · rw [cycle_invasion_rates]
    norm_num [Fin.sum_univ_succ, weights1346, cycleRates]
  · apply vl_1346 <;> norm_num [Pi.sub_apply, cycleNode, h2, h5]

theorem drift_12346 (x : State) (h5 : x 4 = 0) (h3 : 0 ≤ x 2) :
    entropyDrift weights12346 x (cycleNode 2) ≤
      -((∑ i, (x - cycleNode 2) i ^ 2) / 2000) := by
  apply drift_le_of_saturation
  · rw [cycle_invasion_rates]
    norm_num [Fin.sum_univ_succ, weights12346, cycleRates, cycleNode]
    linarith
  · exact vl_12346 _ (by norm_num [Pi.sub_apply, cycleNode, h5])

theorem drift_12356 (x : State) (h4 : x 3 = 0) (h2 : 0 ≤ x 1) (h5 : 0 ≤ x 4) :
    entropyDrift weights12356 x (cycleNode 0) ≤
      -((∑ i, (x - cycleNode 0) i ^ 2) / 2000) := by
  apply drift_le_of_saturation
  · rw [cycle_invasion_rates]
    norm_num [Fin.sum_univ_succ, weights12356, cycleRates, cycleNode]
    linarith
  · exact vl_12356 _ (by norm_num [Pi.sub_apply, cycleNode, h4])

/-! Graph certificates. A motif zero is a wildcard. An embedding must preserve
the sign of every nonzero entry, including in the presence of extra edges. -/
def motif : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![-1,1,1,0,0],![-1,-1,0,1,0],![-1,0,-1,0,0],![0,0,0,-1,-1],![0,1,0,0,-1]],
    ![![-1,1,1,0,0],![0,-1,1,1,0],![-1,0,-1,0,0],![0,0,0,-1,-1],![0,1,0,0,-1]],
    ![![-1,1,1,0,0],![0,-1,0,0,-1],![-1,0,-1,-1,0],![0,0,1,-1,0],![1,0,0,0,-1]],
    ![![-1,0,1,0,0],![0,-1,1,1,0],![-1,0,-1,1,1],![0,-1,0,-1,0],![0,0,-1,0,-1]]]

def HasTriangle {n : ℕ} (M : Fin n → Fin n → ℤ) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ M b a ≠ 0 ∧ M c b ≠ 0 ∧ M a c ≠ 0

theorem motif_triangles (m : Fin 4) : HasTriangle (motif m) := by
  fin_cases m
  · exact ⟨1, 4, 3, by decide⟩
  · exact ⟨1, 4, 3, by decide⟩
  · exact ⟨0, 4, 1, by decide⟩
  · exact ⟨3, 2, 1, by decide⟩

theorem triangle_free : ¬ HasTriangle witnessA := by
  unfold HasTriangle
  decide

def Embeds (m : Fin 4) : Prop :=
  ∃ e : Fin 5 ↪ Fin 6, ∀ i j, motif m i j ≠ 0 → 0 < motif m i j * witnessA (e i) (e j)

theorem avoids_motifs (m : Fin 4) : ¬ Embeds m := by
  rintro ⟨e, he⟩
  obtain ⟨a,b,c,hab,hbc,hca,hba,hcb,hac⟩ := motif_triangles m
  have hmap (i j : Fin 5) (h : motif m i j ≠ 0) : witnessA (e i) (e j) ≠ 0 := by
    intro hz
    have hpos := he i j h
    simp [hz] at hpos
  exact triangle_free ⟨e a,e b,e c,e.injective.ne hab,e.injective.ne hbc,e.injective.ne hca,
    hmap b a hba,hmap c b hcb,hmap a c hac⟩

end
end Maths.Counterexample
