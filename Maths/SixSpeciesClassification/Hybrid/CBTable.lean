import Maths.SixSpeciesClassification.Hybrid.CBSelection
import Maths.SixSpeciesClassification.Hybrid.CBRatios

/-! Restrict to the eight-row ratio system. The W and N rows may
each include B, independently. If both versions of a row are
occupied, the coverage test rejects this comparison. -/

namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Joint60Support (Species)
open Joint60Support.Species
open ExtraBE (Parameters rate Fits)
open CondensedReturns (Record)
open ProfileAUVWMixtures (Mask resident)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false

open Joint60Support (Row gain loss total)
open Joint60Support.Row

namespace RatioRows

def rows : List Row := [U,V,R,S,L,M,W,N]

def role (pt : Raw.Point) (b n : Bool) (j : Row) : Mask :=
  match pt with
  | .p523 | .p525 =>
    match j with
    | U => 25
    | V => 28
    | R => 38
    | S => 39
    | L => 44
    | M => 45
    | W => if b then 51 else 49
    | N => if n then 54 else 52
  | .p1540 | .p1542 =>
    match j with
    | U => 22
    | V => 28
    | R => 41
    | S => 43
    | L => 44
    | M => 46
    | W => if b then 51 else 50
    | N => if n then 57 else 56

def masks (pt : Raw.Point) (b n : Bool) : Finset Mask :=
  {role pt b n U,role pt b n V,role pt b n R,role pt b n S,
   role pt b n L,role pt b n M,role pt b n W,role pt b n N}

set_option maxHeartbeats 18000000 in
theorem restrict_sum (pt : Raw.Point) (b n : Bool) {w : Mask → ℝ} (nn : ∀ s, 0 ≤ w s)
    (inside : ∀ s, 0 < w s → ∃ j, role pt b n j = s) (f : Mask → ℝ) :
    (∑ s, w s * f s) = total (fun j => w (role pt b n j) * f (role pt b n j)) := by
  have eq : (∑ s ∈ masks pt b n, w s * f s) = ∑ s, w s * f s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ absent
    rcases (nn s).eq_or_lt with z | pos
    · rw [← z, zero_mul]
    obtain ⟨j,rfl⟩ := inside s pos
    exact (absent (by cases j <;> simp [masks])).elim
  rw [← eq,masks]
  rw [Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_insert (by cases pt <;> cases b <;> cases n <;> decide +kernel),
      Finset.sum_singleton]
  simp only [total,add_assoc]

def shape (pt : Raw.Point) (b n : Bool) (j : Row) : Bool :=
  ((residents j).all fun i => decide (i ≠ B) && resident (role pt b n j) (Raw.index pt i)) &&
    ((zeros j).all fun i => !resident (role pt b n j) (Raw.index pt i))

theorem shapes (pt : Raw.Point) (b n : Bool) (j : Row) : shape pt b n j = true := by
  cases pt <;> cases b <;> cases n <;> cases j <;> decide +kernel

def fits (c : Chart) (b n : Bool) (j : Row) : Bool :=
  let s := role c.pt b n j
  decide (s ∈ c.rows → c.up s (gain j) = true ∧
    (species.all fun i => decide (i ≠ B → loss j ≠ some i → c.safe s i = true)) = true)

def table (c : Chart) (b n : Bool) : Bool :=
  (c.rows.all fun s => rows.any fun j => decide (role c.pt b n j = s)) &&
    rows.all (fits c b n)

end RatioRows

open RatioRows

def Chart.testRatios (c : Chart) : Bool :=
  table c (decide (role c.pt true true W ∈ c.rows)) (decide (role c.pt true true N ∈ c.rows))

variable {c : Chart} {p : Parameters} {t : ℝ} {w : Mask → ℝ}
  {x : Mask → Pop} {P : Mask → Fin 6 → Prop} {s : Mask}

theorem Reads.excludeTable (h : Reads c p t w x P) {b n : Bool}
    (ok : table c b n = true) : False := by
  obtain ⟨cover,tests⟩ := Bool.and_eq_true_iff.mp ok
  have inside (u : Mask) (hu : 0 < w u) : ∃ j, role c.pt b n j = u := by
    obtain ⟨j,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover u ((h.here u).mpr hu))
    exact ⟨j,of_decide_eq_true e⟩
  let m := role c.pt b n
  have signs (j : Row) (hj : 0 < w (m j)) :
      c.up (m j) (gain j) = true ∧
      (species.all fun i => decide (i ≠ B → Joint60Support.loss j ≠ some i → c.safe (m j) i = true)) = true :=
    of_decide_eq_true (List.all_eq_true.mp tests j (by cases j <;> decide)) ((h.here _).mpr hj)
  refine ratios (p := p) (x := fun j => x (m j)) (w := fun j => w (m j))
    ⟨⟨fun j => h.law.nn (m j),?_,?_,?_,?_⟩,
      fun j hj => h.nn ((h.here _).mpr hj),?_,?_⟩
  · obtain ⟨u,hu⟩ := h.law.occupied
    obtain ⟨j,rfl⟩ := inside u hu
    exact ⟨j,hu⟩
  · intro j hj
    have hi : gain j ≠ B := by cases j <;> decide
    rw [← unchanged p t _ hi]
    exact (h.up ((h.here _).mpr hj) _ (signs j hj).1).2
  · intro j hj i hi l
    rw [← unchanged p t _ hi]
    exact h.safe ((h.here _).mpr hj) i
      (of_decide_eq_true (List.all_eq_true.mp (signs j hj).2 i (by cases i <;> decide)) hi l)
  · intro i hi
    have eq := restrict_sum c.pt b n h.law.nn inside (fun u => growth p t (x u) i)
    have le := eq.symm.trans_le (h.law.mean i)
    simpa only [unchanged p t _ hi] using le
  · intro j hj i mem
    have flag := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (shapes c.pt b n j)).1 i mem
    obtain ⟨other,on⟩ := Bool.and_eq_true_iff.mp flag
    refine ⟨(h.live ((h.here _).mpr hj) i on).1,?_⟩
    rw [← unchanged p t _ (of_decide_eq_true other)]
    exact (h.live ((h.here _).mpr hj) i on).2
  · intro j hj i mem
    have flag := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (shapes c.pt b n j)).2 i mem
    exact h.zero ((h.here _).mpr hj) i (by simpa [Chart.lives,m] using flag)

theorem Reads.excludeRatios (h : Reads c p t w x P) (ok : c.testRatios = true) : False :=
  h.excludeTable ok

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``RatioRows.restrict_sum, ``RatioRows.shapes, ``Reads.excludeTable, ``Reads.excludeRatios] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB
