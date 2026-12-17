import Maths.SixSpeciesClassification.Hybrid.ExtraBERaw
import Maths.SixSpeciesClassification.Hybrid.Joint60Faces

/-! Transport normalized scalar comparisons to weighted formal faces.
Signs are required only where mass is positive. At BEF one of two
specified absent species must grow, with no condition on the other. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE.Faces
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)
open Joint60Support.Species Row
open Raw (Point Layout coords layout index key RawTable)
open Joint60Faces (population)

set_option maxHeartbeats 12000000

/-- Original supports in each of the eight matrix orders. -/
def support : Layout → Row → Mask
  | .bacdef, U => 22
  | .bacdef, V => 28
  | .bacdef, R => 41
  | .bacdef, S => 43
  | .bacdef, L => 44
  | .bacdef, M => 46
  | .bacdef, W => 51
  | .bacdef, N => 57
  | .bacdef, J => 53
  | .bacdef, W0 => 49
  | .abcdef, U => 21
  | .abcdef, V => 28
  | .abcdef, R => 42
  | .abcdef, S => 43
  | .abcdef, L => 44
  | .abcdef, M => 45
  | .abcdef, W => 51
  | .abcdef, N => 58
  | .abcdef, J => 54
  | .abcdef, W0 => 50
  | .abcdfe, U => 37
  | .abcdfe, V => 44
  | .abcdfe, R => 26
  | .abcdfe, S => 27
  | .abcdfe, L => 28
  | .abcdfe, M => 29
  | .abcdfe, W => 51
  | .abcdfe, N => 58
  | .abcdfe, J => 54
  | .abcdfe, W0 => 50
  | .abdcef, U => 25
  | .abdcef, V => 28
  | .abdcef, R => 38
  | .abdcef, S => 39
  | .abdcef, L => 44
  | .abdcef, M => 45
  | .abdcef, W => 51
  | .abdcef, N => 54
  | .abdcef, J => 58
  | .abdcef, W0 => 50
  | .adcbfe, U => 37
  | .adcbfe, V => 38
  | .adcbfe, R => 26
  | .adcbfe, S => 27
  | .adcbfe, L => 22
  | .adcbfe, M => 23
  | .adcbfe, W => 57
  | .adcbfe, N => 58
  | .adcbfe, J => 60
  | .adcbfe, W0 => 56
  | .adcbef, U => 21
  | .adcbef, V => 22
  | .adcbef, R => 42
  | .adcbef, S => 43
  | .adcbef, L => 38
  | .adcbef, M => 39
  | .adcbef, W => 57
  | .adcbef, N => 58
  | .adcbef, J => 60
  | .adcbef, W0 => 56
  | .acbdef, U => 19
  | .acbdef, V => 26
  | .acbdef, R => 44
  | .acbdef, S => 45
  | .acbdef, L => 42
  | .acbdef, M => 43
  | .acbdef, W => 53
  | .acbdef, N => 60
  | .acbdef, J => 54
  | .acbdef, W0 => 52
  | .acbdfe, U => 35
  | .acbdfe, V => 42
  | .acbdfe, R => 28
  | .acbdfe, S => 29
  | .acbdfe, L => 26
  | .acbdfe, M => 27
  | .acbdfe, W => 53
  | .acbdfe, N => 60
  | .acbdfe, J => 54
  | .acbdfe, W0 => 52

def mask (pt : Point) (s : Row) : Mask := support (layout pt) s

theorem marks (l : Layout) (s : Row) (i : Species) :
    resident (support l s) (coords l i) = decide (cell s i = .resident) := by
  cases l <;> cases s <;> cases i <;> decide +kernel

def masks (l : Layout) : Finset Mask :=
  {support l U, support l V, support l R, support l S, support l L,
   support l M, support l W, support l N, support l J, support l W0}

private theorem listed (l : Layout) (s : Row) : support l s ∈ masks l := by
  cases l <;> cases s <;> decide +kernel

/-- Every mask of positive mass occurs once. Zero-mass masks outside
the list contribute zero for any choice of formal rate. -/
theorem restrict_sum {l : Layout} {w : Mask → ℝ} (nonneg : ∀ s, 0 ≤ w s)
    (inside : ∀ s, 0 < w s → ∃ j, support l j = s) (f : Mask → ℝ) :
    (∑ s, w s * f s) = total (fun j => w (support l j) * f (support l j)) := by
  have eq : (∑ s ∈ masks l, w s * f s) = ∑ s, w s * f s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ absent
    have z : w s = 0 := by
      rcases (nonneg s).eq_or_lt with h | h
      · exact h.symm
      obtain ⟨j, rfl⟩ := inside s h
      exact (absent (listed l j)).elim
    rw [z, zero_mul]
  rw [← eq, masks]
  rw [Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_singleton]
  simp only [total, add_assoc]

def Signs (a : Role) (P : Prop) : Prop :=
  match a with
  | .up => P
  | .weak => ¬P
  | .resident | .absent => True

noncomputable section

variable {pt : Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

/-- The mixed BEF sign is a disjunction rather than two prescribed signs. -/
structure Compatible (pt : Point) (v : WeightedFaces σ Q r) : Prop where
  inside : ∀ s, 0 < v.w s → ∃ j, mask pt j = s
  signs : ∀ j, 0 < v.w (mask pt j) → ∀ i,
    Signs (cell j i) (positive σ Q r (mask pt j) (index pt i))
  extra : 0 < v.w (mask pt W0) →
    positive σ Q r (mask pt W0) (index pt A) ∨ positive σ Q r (mask pt W0) (index pt C)

theorem read (v : WeightedFaces σ Q r) (s : Mask) (hs : 0 < v.w s)
    (i : Fin 6) (a : Role) (hr : resident s i = decide (a = .resident))
    (sign : Signs a (positive σ Q r s i)) :
    Fits (population σ Q r s i) (perCapita (relabel σ Q) (r ∘ σ) (population σ Q r s) i) a := by
  have mem := mem_display σ s i
  have zero (h : resident s i = false) : population σ Q r s i = 0 :=
    formalFace_absent _ _ _ _ (mt mem.mp (Bool.eq_false_iff.mp h))
  rw [Joint60Faces.growth]
  cases a with
  | resident =>
    have res : resident s i = true := by simpa using hr
    exact ⟨v.physical _ hs (σ i) (mem.mpr res), v.resident_zero _ hs i res⟩
  | up => exact ⟨zero (by simpa using hr), sign⟩
  | weak => exact ⟨zero (by simpa using hr), le_of_not_gt sign⟩
  | absent => exact zero (by simpa using hr)

def pop (pt : Point) (σ : Equiv.Perm (Fin 6)) (Q : Interaction) (r : State)
    (s : Mask) (i : Species) : ℝ := population σ Q r s (index pt i)

/-- Read a single normalized cell at an arbitrary occupied mask, including
one of the isolated masks outside the ten-row table. -/
theorem read_normalized (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (s : Mask) (hs : 0 < v.w s) (i : Species) (a : Role)
    (hr : resident s (index pt i) = decide (a = .resident))
    (sign : Signs a (positive σ Q r s (index pt i))) :
    Fits (pop pt σ Q r s i) (rate (Raw.params h (r ∘ σ)) (pop pt σ Q r s) i) a := by
  have raw := read v s hs (index pt i) a hr sign
  rw [Raw.growth h] at raw
  exact Raw.fits_of_mul (Raw.speed_pos h i) raw

theorem table (v : WeightedFaces σ Q r) (hyp : Compatible pt v) :
    RawTable pt (relabel σ Q) (r ∘ σ) (fun j => v.w (mask pt j))
      (fun j => population σ Q r (mask pt j)) where
  nonneg := fun j => v.nonneg (mask pt j)
  occupied := by
    obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
      (by rw [v.mass]; exact zero_lt_one)
    obtain ⟨j,rfl⟩ := hyp.inside s hs
    exact ⟨j,hs⟩
  rows := by
    intro j hj i
    exact read v (mask pt j) hj (index pt i) (cell j i)
      (marks (layout pt) j i) (hyp.signs j hj i)
  extra := by
    intro h0
    simpa only [Joint60Faces.growth, positive] using hyp.extra h0
  mean := by
    intro i
    have cut := restrict_sum (l := layout pt) v.nonneg hyp.inside
      (fun s => formalRate Q r (FamilyFaceGeometry.cell ((encode σ).symm s)) (σ i))
    simpa only [Joint60Faces.growth, mask] using cut.symm.trans_le (v.saturated i)

theorem excludes (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (hyp : Compatible pt v) : False :=
  Raw.excludes h (table v hyp)

open Lean Elab Command in
run_cmd do
  for decl in #[``marks, ``restrict_sum, ``read, ``read_normalized, ``table, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE.Faces
