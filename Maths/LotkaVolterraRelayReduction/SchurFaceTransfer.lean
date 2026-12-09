import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Transport of original loss and persistence certificates through scalar Schur elimination. -/
namespace Maths.LotkaVolterraRelayReduction.SchurFaceTransfer
open CertifiedFace
variable {n : ℕ} (D : Input (Fin (n+1))) (p : Fin (n+1)) (l : Fin n)

/-- Lift a possible retained support by adjoining the resident pivot. -/
def lift (p : Fin (n+1)) (T : Finset (Fin n)) := insert p (T.map p.succAboveEmb)

@[simp] theorem keep_mem_lift (T : Finset (Fin n)) (i : Fin n) :
    p.succAbove i ∈ lift p T ↔ i ∈ T := by
  rw [lift, Finset.mem_insert, or_iff_right (Fin.succAbove_ne p i)]
  exact Finset.mem_map' (f := p.succAboveEmb)

/-- The new separator on each support uses exactly the original weight and dual
rows indexed by the lifted support. Its infeasibility flag is copied too. -/
def reduce : Input (Fin n) where
  A := Catalogue.schurA D.A p p.succAbove
  r := Catalogue.schurR D.A D.r p p.succAbove
  loser := l
  cap i := D.cap (p.succAbove i)
  weight i := D.weight (p.succAbove i)
  loss i := D.loss (p.succAbove i)
  dual T i := D.dual (lift p T) (p.succAbove i)
  reject T := D.reject (lift p T)

theorem coeff_reduce (T : Finset (Fin n)) :
    (reduce D p l).coeff T = (D.coeff (lift p T)) ∘ p.succAbove := by
  funext i
  cases flag : D.reject (lift p T) <;> by_cases h : i ∈ T <;>
    simp [Input.coeff, reduce, flag, h, keep_mem_lift]

/-- Source expression for evaluating an affine certificate on the pivot nullcline. -/
def corrected (v : Fin (n+1) → ℚ) (c a : ℚ) := c - D.slope v p * a / D.A p p

private theorem transport_column (hd : D.A p p ≠ 0) (v y : Fin (n+1) → ℚ) :
    (∑ j, v (p.succAbove j) * (y (p.succAbove j) - D.A (p.succAbove j) p * y p / D.A p p)) =
      corrected D p v (∑ j, v j * y j) (y p) := by
  unfold corrected Input.slope
  rw [Fin.sum_univ_succAbove (fun j => v j * y j) p,
      Fin.sum_univ_succAbove (fun j => v j * D.A j p) p]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have term (j : Fin n) : v (p.succAbove j) * (D.A (p.succAbove j) p * y p / D.A p p) =
      (v (p.succAbove j) * D.A (p.succAbove j) p) * y p / D.A p p := by ring
  simp_rw [term]
  rw [← Finset.sum_div,← Finset.sum_mul]
  field_simp [hd]
  ring

theorem intercept_reduce (hd : D.A p p ≠ 0) (v : Fin (n+1) → ℚ) :
    (reduce D p l).intercept (v ∘ p.succAbove) = corrected D p v (D.intercept v) (D.r p) :=
  transport_column D p hd v D.r

theorem slope_reduce (hd : D.A p p ≠ 0) (v : Fin (n+1) → ℚ) (j : Fin n) :
    (reduce D p l).slope (v ∘ p.succAbove) j =
      corrected D p v (D.slope v (p.succAbove j)) (D.A p (p.succAbove j)) :=
  transport_column D p hd v (fun i => D.A i (p.succAbove j))

/-- The support separator is strict at every point positive on the support. -/
def StrictOn {ι : Type*} (T : Finset ι) (c : ℚ) (b : ι → ℚ) :=
  0 ≤ c ∧ (∀ j ∈ T, 0 ≤ b j) ∧ (0 < c ∨ ∃ j ∈ T, 0 < b j)

def Signs {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Input ι) : Prop :=
  (∀ T, ¬ F.target ⊆ T → StrictOn T (F.intercept (F.coeff T)) (F.slope (F.coeff T))) ∧
    F.intercept F.loss < 0 ∧ ∀ j, F.slope F.loss j ≤ 0

/-- An exact test for the inherited rows, written entirely in the original
coefficients. A different choice of certificate can have a different verdict. -/
def Passes : Prop :=
  (∀ T : Finset (Fin n), ¬ Finset.univ.erase l ⊆ T →
    let v := D.coeff (lift p T)
    StrictOn T (corrected D p v (D.intercept v) (D.r p))
      (fun j => corrected D p v (D.slope v (p.succAbove j)) (D.A p (p.succAbove j)))) ∧
  corrected D p D.loss (D.intercept D.loss) (D.r p) < 0 ∧
  ∀ j, corrected D p D.loss (D.slope D.loss (p.succAbove j)) (D.A p (p.succAbove j)) ≤ 0

instance {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (c : ℚ) (b : ι → ℚ) :
    Decidable (StrictOn T c b) := by unfold StrictOn; infer_instance
instance : Decidable (Passes D p l) := by unfold Passes; infer_instance

theorem signs_iff (hd : D.A p p ≠ 0) : Signs (reduce D p l) ↔ Passes D p l := by
  unfold Signs Passes StrictOn
  simp only [coeff_reduce,intercept_reduce D p l hd,slope_reduce D p l hd]
  change (_ ∧ (reduce D p l).intercept (D.loss ∘ p.succAbove) < 0 ∧
    ∀ j, (reduce D p l).slope (D.loss ∘ p.succAbove) j ≤ 0) ↔ _
  rw [intercept_reduce D p l hd]
  simp_rw [slope_reduce D p l hd]
  rfl

/-- A cheaper sufficient test: the original signed loss and all the required
original separators have zero slope in the eliminated coordinate. -/
def Cancels : Prop :=
  D.slope D.loss p = 0 ∧ ∀ T : Finset (Fin n), ¬ Finset.univ.erase l ⊆ T →
    D.slope (D.coeff (lift p T)) p = 0
instance : Decidable (Cancels D p l) := by unfold Cancels; infer_instance

theorem passes_of_cancels (ok : D.Valid) (hl : p.succAbove l = D.loser)
    (flat : Cancels D p l) : Passes D p l := by
  refine ⟨?_,?_,?_⟩
  · intro T missing
    have lifted : ¬ D.target ⊆ lift p T := by
      intro sub
      apply missing
      intro i hi
      apply (keep_mem_lift p T i).mp
      apply sub
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      rw [← hl]
      exact p.succAboveEmb.injective.ne (Finset.mem_erase.mp hi).1
    obtain ⟨c,b,strict⟩ := ok.2.2.2.2.1 (lift p T) lifted
    dsimp only
    simp only [corrected,flat.2 T missing,zero_mul,zero_div,sub_zero]
    refine ⟨c,fun j hj => b _ ((keep_mem_lift p T j).mpr hj),?_⟩
    rcases strict with h | ⟨i,hi,h⟩
    · exact Or.inl h
    · have ne : i ≠ p := by intro eq; rw [eq,flat.2 T missing] at h; exact lt_irrefl _ h
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
      exact Or.inr ⟨j,(keep_mem_lift p T j).mp hi,h⟩
  · simpa [corrected,flat.1] using ok.2.2.2.2.2.2.1
  · intro j
    simpa [corrected,flat.1] using ok.2.2.2.2.2.2.2 (p.succAbove j)

/-- The source-side test supplies all loss and persistence obligations in
the existing face certificate API. Box invariance is a separate input. -/
theorem valid_of_passes (ok : D.Valid) (hd : D.A p p < 0) (hl : p.succAbove l = D.loser)
    (residents : (Finset.univ.erase l).Nonempty) (pass : Passes D p l)
    (caps : (reduce D p l).Caps) : (reduce D p l).Valid := by
  obtain ⟨persist,loss,slopes⟩ := (signs_iff D p l hd.ne).mpr pass
  refine ⟨caps,residents,?_,?_,persist,?_,loss,slopes⟩
  · change D.weight (p.succAbove l) = 0; rw [hl]; exact ok.2.2.1
  · intro i hi
    apply ok.2.2.2.1
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rw [← hl]
    exact p.succAboveEmb.injective.ne (Finset.mem_erase.mp hi).1
  · change D.loss (p.succAbove l) = 1; rw [hl]; exact ok.2.2.2.2.2.1

/-- Source-only screen for a cycle with equally sized connecting faces. Each
face supplies its own local indices for the candidate and retained loser. -/
def Selects {N n K : ℕ} (C : CertifiedCycle.Packet N (n+1) K) (i : Fin N) : Prop :=
  (∀ k, 0 < C.node k i) ∧ ∀ k, ∃ p : Fin (n+1), ∃ l : Fin n,
    (C.face k).order p = i ∧ (C.face k).data.A p p < 0 ∧
    p.succAbove l = (C.face k).data.loser ∧ Passes (C.face k).data p l

instance {N n K : ℕ} (C : CertifiedCycle.Packet N (n+1) K) (i : Fin N) :
    Decidable (Selects C i) := by unfold Selects; infer_instance

/-! A three-species face distinguishes exact sign transfer from cancellation.
In the order (resident, pivot, loser) the pivot grows at rate t + 3x - z. -/
namespace Control

def face (t : ℚ) : Input (Fin 3) where
  A := ![![-1,0,0], ![3,-1,0], ![0,-1,-1]]
  r := ![1,t,-1]
  loser := 2
  cap := ![2,8,1]
  weight := ![3,1,0]
  loss := ![0,0,1]
  dual _ i := if i = 1 then 1 else 0
  reject _ := false

/-- The same valid signed loss has a nonzero pivot slope in both models.
Its reduced intercept is -2 at t = 1 and +1 at t = -2. -/
theorem nonzero_slope_controls :
    (face 1).Valid ∧ (face (-2)).Valid ∧
    ¬ Cancels (face 1) 1 1 ∧ Passes (face 1) 1 1 ∧ ¬ Passes (face (-2)) 1 1 ∧
    corrected (face 1) 1 (face 1).loss ((face 1).intercept (face 1).loss) ((face 1).r 1) = -2 ∧
    corrected (face (-2)) 1 (face (-2)).loss ((face (-2)).intercept (face (-2)).loss)
      ((face (-2)).r 1) = 1 := by decide +kernel

end Control
end Maths.LotkaVolterraRelayReduction.SchurFaceTransfer
