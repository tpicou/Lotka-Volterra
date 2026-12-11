import Maths.SixSpeciesClassification.B1Realization
import Maths.SixSpeciesClassification.FaceWeightedBoundary

/-! Exact support and invariant-mean certificates for the published B1 matrix. -/
namespace B1Localization
open Maths.Counterexample Maths.SixSpeciesClassification
open B1Realization Terminal ResidentMeanBridge Finset
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
abbrev Mask := Fin 64
abbrev Species := Fin 6

def members (s : Mask) : Finset Species := univ.filter fun i => s.val.testBit i.val

theorem members_surjective : ∀ S : Finset Species, ∃ s : Mask, members s = S := by
  decide +kernel

def chart (f : Species) : Fin 2 → Mask :=
  ![![54,58],![29,57],![57,58],![39,54],![15,39],![15,29]] f

def powers (f : Species) : Fin 2 → Species → ℕ :=
  ![![![0,5,1,0,3,4], ![0,4,0,1,2,3]],
    ![![2,0,1,1,3,0], ![2,0,0,1,4,1]],
    ![![4,0,0,1,1,2], ![0,4,0,1,2,3]],
    ![![2,2,1,0,0,1], ![0,1,1,0,4,1]],
    ![![2,2,1,1,0,0], ![2,2,1,0,0,1]],
    ![![2,2,1,1,0,0], ![236,0,15,1,2,0]]] f

def Rich (S : Finset Species) : Prop := ∃ k, members (node k) ⊆ S
instance (S : Finset Species) : Decidable (Rich S) := by unfold Rich; infer_instance

def Feasible (s : Mask) : Prop := ∀ i ∈ members s, 0 < faceQ s i
instance (s : Mask) : Decidable (Feasible s) := by unfold Feasible; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem arithmetic :
    (∀ f b i, 0 < powers f b i ↔ i ∈ members (chart f b)) ∧
    (∀ f (s : Mask), f ∉ members s →
      (Rich (members s) ↔ ∃ b, members (chart f b) ⊆ members s)) ∧
    (∀ s : Mask, Feasible s → members s ≠ Finset.univ → Rich (members s) → ∃ k, s = node k) ∧
    (∀ f b (s : Mask), f ∉ members s → Feasible s → ¬ Rich (members s) →
      (1:ℚ) ≤ ∑ i, (powers f b i : ℚ) *
        ((rate b1 s i : ℚ)/(b1.denominator[s.val]! : ℚ))) := by decide +kernel

private abbrev Rows := Array (Array ℤ)
private def tabulate (a : Species → Species → ℤ) : Rows :=
  Array.ofFn fun i => Array.ofFn (a i)
private def entry (a : Rows) (i j : Species) : ℤ := (a[i.val]!)[j.val]!
private theorem entry_tabulate (a : Species → Species → ℤ) (i j) :
    entry (tabulate a) i j = a i j := by simp [entry,tabulate]

private def padded (s : Mask) := tabulate fun i j =>
  if i ∈ members s then b1.interaction i j else if i = j then 1 else 0
private def pivot (a : Rows) (k : Species) : Rows := tabulate fun i j =>
  if i = k then entry a i j else entry a k k * entry a i j - entry a i k * entry a k j
private def eliminate (a : Rows) : List Species → Rows
  | [] => a
  | k :: ks => eliminate (pivot a k) ks
private def reduced (s : Mask) := eliminate (padded s) (List.finRange 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem reduced_diagonal : ∀ s : Mask, ∀ i j : Species,
    (entry (reduced s) i j ≠ 0 ↔ i = j) := by decide +kernel

private def NullVector (a : Rows) (y : State) := ∀ i, ∑ j, (entry a i j : ℝ) * y j = 0

private theorem pivot_preserves {a : Rows} {y : State} (h : NullVector a y) (k : Species) :
    NullVector (pivot a k) y := by
  intro i
  by_cases hi : i = k
  · simpa only [pivot,entry_tabulate,ite_eq_left hi] using h i
  simp only [pivot,entry_tabulate,ite_eq_right hi,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,← Finset.mul_sum,h i,h k,mul_zero,sub_zero]

private theorem eliminate_preserves (ks : List Species) {a : Rows} {y : State}
    (h : NullVector a y) : NullVector (eliminate a ks) y := by
  induction ks generalizing a with
  | nil => exact h
  | cons k ks ih => exact ih (pivot_preserves h k)

theorem physical_face {s : Mask} {x : State}
    (resident : ∀ i ∈ members s, affineGrowth A r x i = 0)
    (absent : ∀ i ∉ members s, x i = 0) : x = face s := by
  let y : State := x - face s
  have null : NullVector (padded s) y := by
    intro i
    by_cases hi : i ∈ members s
    · simp only [padded, entry_tabulate, ite_eq_left hi, y, Pi.sub_apply, mul_sub, sum_sub_distrib]
      have hr := resident i hi
      have hf := face_rates s i
      have bit : s.val.testBit i.val = true := (mem_filter.mp hi).2
      simp [Terminal.rate, bit] at hf
      change r i + ∑ j, (b1.interaction i j : ℝ) * x j = 0 at hr
      change r i + ∑ j, (b1.interaction i j : ℝ) * face s j = 0 at hf
      linarith
    · have bit : s.val.testBit i.val = false := by
        simpa [members] using hi
      have hz : face s i = 0 := by simp [face, faceQ, density,bit]
      simp [padded,entry_tabulate,hi,y,absent i hi,hz]
  have finish := eliminate_preserves (List.finRange 6) null
  funext i
  have eq : (entry (reduced s) i i : ℝ) * y i = 0 := by
    have row := finish i
    change ∑ j, (entry (reduced s) i j : ℝ) * y j = 0 at row
    rw [sum_eq_single i] at row
    · exact row
    · intro j _ hj
      simp [(not_ne_iff.mp (fun h => hj ((reduced_diagonal s i j).mp h).symm))]
    · simp
  have nz : (entry (reduced s) i i : ℝ) ≠ 0 := by exact_mod_cast (reduced_diagonal s i i).mpr rfl
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)

end B1Localization
