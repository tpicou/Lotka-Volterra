import Maths.SixSpeciesClassification.Hosts.SupportChartData
import Maths.SixSpeciesClassification.CatalogueWitnesses
import Maths.SixSpeciesClassification.ContractingWindows

/-! Finite certificates for lifted relay matrices in the locked catalogue.
Each support row stores six rational coordinates with a shared positive denominator. -/
namespace RelayHosts
open Maths.Counterexample Maths.SixSpeciesClassification ResidentMeanBridge Finset SupportCharts

structure Packet where
  label : String
  index : Fin 49
  interaction : Species → Species → ℤ
  intrinsic : Species → ℤ
  layout : Layout 4 3
  w : Species → ℕ
  powers : Fin 5 → Fin 2 → Species → ℕ
  rank : Species → ℕ
  rows : Array (Array ℤ)

namespace Packet
def seed (F : Packet) : Seed := catalogue[F.index.val]'(by
  have h : catalogue.length = 49 := by decide +kernel
  simpa only [h] using F.index.isLt)
def faceQ (F : Packet) (s : Mask) (i : Species) : ℚ :=
  ((F.rows[s.val]!)[i.val]! : ℚ) / ((F.rows[s.val]!)[6]! : ℚ)
def feasible (F : Packet) (s : Mask) : Prop := ∀ i ∈ members s, 0 < F.faceQ s i
instance (F : Packet) (s : Mask) : Decidable (F.feasible s) := by unfold feasible; infer_instance
def rateQ (F : Packet) (s : Mask) (i : Species) : ℚ :=
  (F.intrinsic i : ℚ) + ∑ j, (F.interaction i j : ℚ) * F.faceQ s j
def A (F : Packet) : Interaction := fun i j => F.interaction i j
def r (F : Packet) : State := fun i => F.intrinsic i
def face (F : Packet) (s : Mask) : State := fun i => F.faceQ s i
end Packet
private abbrev Rows := Array (Array ℤ)
private def tabulate (a : Species → Species → ℤ) : Rows :=
  Array.ofFn fun i => Array.ofFn (a i)
private def entry (a : Rows) (i j : Species) : ℤ := (a[i.val]!)[j.val]!
private theorem entry_tabulate (a : Species → Species → ℤ) (i j) :
    entry (tabulate a) i j = a i j := by simp [entry,tabulate]

private def padded (F : Packet) (s : Mask) := tabulate fun i j =>
  if i ∈ members s then F.interaction i j else if i = j then 1 else 0
private def pivot (a : Rows) (k : Species) : Rows := tabulate fun i j =>
  if i = k then entry a i j else entry a k k * entry a i j - entry a i k * entry a k j
private def eliminate (a : Rows) : List Species → Rows
  | [] => a
  | k :: ks => eliminate (pivot a k) ks
private def reduced (F : Packet) (s : Mask) := eliminate (padded F s) (List.finRange 6)


structure Packet.Checks (F : Packet) (rowCheck : Prop) : Prop where
  shape : F.rows.size = 64 ∧ ∀ s : Mask, F.rows[s.val]!.size = 7 ∧ 0 < (F.rows[s.val]!)[6]!
  catalogueRow : rowCheck
  diagonal : ∀ i, F.interaction i i < 0
  ranked : ∀ i j : Species, j ≠ i → 0 < F.interaction i j → F.rank j < F.rank i
  weights : ∀ i, 0 < F.w i ↔ ∃ f, F.layout.active f = i
  start : ∃ j, F.layout.active 0 ∉ members (F.layout.node j)
  chart : ∀ f s, F.layout.active f ∉ members s →
    (F.layout.Rich (members s) ↔ ∃ b, ∀ i, 0 < F.powers f b i → i ∈ members s)
  resident : ∀ s i, i ∈ members s → F.rateQ s i = 0
  absent : ∀ s i, i ∉ members s → F.faceQ s i = 0
  equilibrium : ∀ i, 0 < F.faceQ 63 i ∧ F.rateQ 63 i = 0
  expansion : ∀ f b s, F.layout.active f ∉ members s → F.feasible s → ¬ F.layout.Rich (members s) →
    (1:ℚ) ≤ ∑ i, (F.powers f b i : ℚ) * F.rateQ s i
  contraction : ∀ s, F.feasible s → members s ≠ Finset.univ → F.layout.Rich (members s) →
    (∑ i, (F.w i : ℚ) * F.rateQ s i) ≤ -1
  nonsingular : ∀ s : Mask, ∀ i j : Species, (entry (reduced F s) i j ≠ 0 ↔ i = j)

abbrev Packet.Valid (F : Packet) := F.Checks (F.seed.name = F.label.toList ∧ F.seed.rows.length = 6 ∧ ∀ i j : Species,
    (F.interaction i j < 0 ↔ F.seed.integerEntry i j < 0) ∧ (0 < F.interaction i j ↔ 0 < F.seed.integerEntry i j))

theorem face_rates (F : Packet) (s : Mask) (i : Species) :
    perCapita F.A F.r (F.face s) i = (F.rateQ s i : ℝ) := by
  simp [Packet.A,Packet.r,Packet.face,perCapita,Packet.rateQ]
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

theorem physical_face (F : Packet) {rowCheck : Prop} (ok : F.Checks rowCheck) {s : Mask} {x : State}
    (resident : ∀ i ∈ members s, affineGrowth F.A F.r x i = 0)
    (absent : ∀ i ∉ members s, x i = 0) : x = F.face s := by
  let y : State := x - F.face s
  have null : NullVector (padded F s) y := by
    intro i
    by_cases hi : i ∈ members s
    · simp only [padded, entry_tabulate, ite_eq_left hi, y, Pi.sub_apply, mul_sub, sum_sub_distrib]
      have hr := resident i hi
      have hf := face_rates F s i
      rw [ok.resident s i hi, Rat.cast_zero] at hf
      change F.r i + ∑ j, (F.interaction i j : ℝ) * x j = 0 at hr
      change F.r i + ∑ j, (F.interaction i j : ℝ) * F.face s j = 0 at hf
      linarith
    · have hz : F.face s i = 0 := by simp [Packet.face,ok.absent s i hi]
      simp [padded,entry_tabulate,hi,y,absent i hi,hz]
  have finish := eliminate_preserves (List.finRange 6) null
  funext i
  have eq : (entry (reduced F s) i i : ℝ) * y i = 0 := by
    have row := finish i
    change ∑ j, (entry (reduced F s) i j : ℝ) * y j = 0 at row
    rw [sum_eq_single i] at row
    · exact row
    · intro j _ hj
      simp [(not_ne_iff.mp (fun h => hj ((ok.nonsingular s i j).mp h).symm))]
    · simp
  have nz : (entry (reduced F s) i i : ℝ) ≠ 0 := by exact_mod_cast (ok.nonsingular s i i).mpr rfl
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)



def Packet.witness (F : Packet) {rowCheck : Prop} (ok : F.Checks rowCheck) : Witness F.layout where
  A := F.A
  r := F.r
  w := F.w
  powers := F.powers
  face := F.face
  rank := F.rank
  diagonal i := by unfold Packet.A; exact_mod_cast ok.diagonal i
  ranked i j hj h := ok.ranked i j hj (by unfold Packet.A at h; exact_mod_cast h)
  weights := ok.weights
  start := ok.start
  chart := ok.chart
  uniqueFace := physical_face F ok
  expansion f b s miss valid poor := by
    have feasible : F.feasible s := fun i hi => Rat.cast_pos.mp (valid i hi)
    change 1 ≤ ∑ i, (F.powers f b i : ℝ) * perCapita F.A F.r (F.face s) i
    simp_rw [face_rates]
    exact_mod_cast ok.expansion f b s miss feasible poor
  contraction s valid proper rich := by
    have feasible : F.feasible s := fun i hi => Rat.cast_pos.mp (valid i hi)
    change (∑ i, (F.w i : ℝ) * perCapita F.A F.r (F.face s) i) ≤ -1
    simp_rw [face_rates]
    exact_mod_cast ok.contraction s feasible proper rich

end RelayHosts
