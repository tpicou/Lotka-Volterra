import Maths.SixSpeciesClassification.Hybrid.Joint60Faces

/-! The singleton record cases at 1781 and 869 need only three occupied
supports. The B rate is nonpositive at X even when F is absent there. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60XNZ
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)
open Joint60Support.Species
open Joint60Scalar (Parameters Fits Role rate)
open Joint60Raw (key index params speed speed_pos)
open Joint60Faces (population)

set_option maxHeartbeats 6000000
noncomputable section

theorem scalar (p : Parameters) (x n z : Species → ℝ)
    (xa : Fits (x A) (rate p x A) .resident)
    (xb : Fits (x B) (rate p x B) .weak)
    (xc : Fits (x C) (rate p x C) .resident)
    (xd : Fits (x D) (rate p x D) .up)
    (na : Fits (n A) (rate p n A) .up)
    (nb : Fits (n B) (rate p n B) .resident)
    (nc : Fits (n C) (rate p n C) .weak)
    (nd : Fits (n D) (rate p n D) .resident)
    (ne : Fits (n E) (rate p n E) .resident)
    (za : Fits (z A) (rate p z A) .weak)
    (zb : Fits (z B) (rate p z B) .up)
    (zc : Fits (z C) (rate p z C) .resident)
    (zd : Fits (z D) (rate p z D) .resident)
    (ze : Fits (z E) (rate p z E) .resident) : False := by
  simp only [Fits, rate] at *
  have fn : x F ≤ n F := by
    by_contra! bad
    linarith only [xb.1, xb.2, nb.1, nb.2, mul_le_mul_of_nonneg_left bad.le p.hd.le]
  have fz : x F ≤ z F := by
    by_contra! bad
    linarith only [xb.1, xb.2, zb.1, zb.2, mul_le_mul_of_nonneg_left bad.le p.hd.le]
  have en : n E < x E := by
    by_contra! bad
    have eq := xc.2
    rw [xb.1, mul_zero] at eq
    linarith only [eq, xc.1, nc.1, nc.2, mul_nonneg p.he nb.1.le,
      mul_le_mul_of_nonneg_left bad p.hf.le, mul_le_mul_of_nonneg_left fn p.hg.le]
  have ez : x E < z E := by
    by_contra! bad
    have eq := xa.2
    rw [xd.1, mul_zero] at eq
    linarith only [eq, xa.1, za.1, za.2, mul_nonneg p.ha.le zd.1.le,
      mul_le_mul_of_nonneg_left bad p.hb.le, mul_le_mul_of_nonneg_left fz p.hc.le]
  have ntz := en.trans ez
  have dd : z D ≤ n D := by
    have eq := nd.2
    rw [nc.1, mul_zero] at eq
    linarith only [eq, zd.2, mul_nonneg p.hh.le zc.1.le,
      mul_le_mul_of_nonneg_left ntz.le p.hi.le]
  have hn := ne.2
  have hz := ze.2
  rw [na.1, mul_zero] at hn
  rw [za.1, mul_zero] at hz
  linarith only [hn, hz, ntz, mul_le_mul_of_nonneg_left dd p.hk.le]

def role (swap : Bool) (s : Mask) (up : Nat) (i : Species) : Role :=
  if resident s (index swap i) then .resident
  else if up.testBit (index swap i).val then .up else .weak

variable {swap : Bool} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

def pop (swap : Bool) (σ : Equiv.Perm (Fin 6)) (Q : Interaction) (r : State)
    (s : Mask) (i : Species) : ℝ := population σ Q r s (index swap i)

/-- Read just the requested cells of a positive-mass formal face. -/
theorem read_cell (h : Realizes (key swap).1 (key swap).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (s : Mask) (hs : 0 < v.w s) (up : Nat)
    (agree : ∀ i, resident s i = false → (positive σ Q r s i ↔ up.testBit i.val = true))
    (i : Species) (a : Role) (ha : role swap s up i = a) :
    Fits (pop swap σ Q r s i) (rate (params h (r ∘ σ)) (pop swap σ Q r s) i) a := by
  subst a
  let j := index swap i
  have mem := mem_display σ s j
  have growth : formalRate Q r (cell ((encode σ).symm s)) (σ j) =
      speed swap (relabel σ Q) i * rate (params h (r ∘ σ)) (pop swap σ Q r s) i :=
    (Joint60Faces.growth σ Q r s j).symm.trans
      (Joint60Raw.growth h (r ∘ σ) (population σ Q r s) i)
  unfold role
  by_cases inFace : resident s j = true
  · rw [ite_eq_left inFace]
    have eq := v.resident_zero s hs j inFace
    rw [growth] at eq
    exact ⟨v.physical _ hs (σ j) (mem.mpr inFace),
      (mul_eq_zero.mp eq).resolve_left (speed_pos h i).ne'⟩
  rw [ite_eq_right inFace]
  have z : pop swap σ Q r s i = 0 := formalFace_absent _ _ _ _ (mt mem.mp inFace)
  have bit := agree j (Bool.eq_false_iff.mpr inFace)
  unfold positive at bit
  rw [growth] at bit
  split
  · rename_i yes
    refine ⟨z, ?_⟩
    apply lt_of_mul_lt_mul_left _ (speed_pos h i).le
    rw [mul_zero]
    exact bit.mpr yes
  · rename_i no
    refine ⟨z, ?_⟩
    apply le_of_mul_le_mul_left _ (speed_pos h i)
    rw [mul_zero]
    exact le_of_not_gt (mt bit.mp no)

open Lean Elab Command in
run_cmd do
  for decl in #[``scalar, ``read_cell] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Joint60XNZ
