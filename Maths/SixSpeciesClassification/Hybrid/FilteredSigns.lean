import Maths.SixSpeciesClassification.Hybrid.FilteredSignsCore

/-! Specialize the four pair comparisons, positive missing growth and
strict loss compensation to the two concrete lists of seven masks.
All finite membership checks below concern the stated lists and bits.
No compatibility of the two host matrices is assumed. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredSigns
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

-- Listed in A, B, C, D, E, F, H order.
def masks1706 : List ℕ := [15,39,54,60,29,56,57]
def masks1723 : List ℕ := [29,15,39,54,60,50,58]

/-- w records the masses and G the growth rates, in original coordinates.
Neither positivity of an individual mass nor nonvanishing of a missing
growth rate is assumed. The compensating loss must be on a missing row. -/
structure SignRules (ms : List ℕ) (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  occupied : ∃ m ∈ ms, 0 < w m
  gain : ∀ m ∈ ms, 0 < w m → ∃ i : Fin 6, m.testBit i.val = false ∧ 0 < G m i
  pair : ∀ m ∈ ms, ∀ n ∈ ms, m ≠ n → 0 < w m → 0 < w n →
    (∃ i : Fin 6, m.testBit i.val = false ∧ n.testBit i.val = true ∧ 0 < G m i) ∨
    (∃ i : Fin 6, n.testBit i.val = false ∧ m.testBit i.val = true ∧ 0 < G n i)
  f1 : 0 < w 39 → 0 < G 39 4
  loss : ∀ m ∈ ms, ∀ i : Fin 6, m.testBit i.val = false → 0 < w m → 0 < G m i →
    ∃ n ∈ ms, n.testBit i.val = false ∧ 0 < w n ∧ G n i < 0

variable {ms : List ℕ} {w : ℕ → ℝ} {G : ℕ → Fin 6 → ℝ}

theorem SignRules.gains (r : SignRules ms w G) (m : ℕ) (is : List (Fin 6))
    (hm : m ∈ ms) (ok : ∀ i : Fin 6, m.testBit i.val = false → i ∈ is) :
    0 < w m → ∃ i ∈ is, Up w G m i := by
  intro hw
  obtain ⟨i,hi,hg⟩ := r.gain m hm hw
  exact ⟨i,ok i hi,hw,hg⟩

theorem SignRules.pairs (r : SignRules ms w G) (m n : ℕ) (is js : List (Fin 6))
    (faces : m ∈ ms ∧ n ∈ ms ∧ m ≠ n)
    (left : ∀ i : Fin 6, m.testBit i.val = false → n.testBit i.val = true → i ∈ is)
    (right : ∀ i : Fin 6, n.testBit i.val = false → m.testBit i.val = true → i ∈ js) :
    0 < w m → 0 < w n → (∃ i ∈ is, Up w G m i) ∨ (∃ j ∈ js, Up w G n j) := by
  intro a b
  rcases r.pair m faces.1 n faces.2.1 faces.2.2 a b with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
  · exact .inl ⟨i,left i hi hj,a,hg⟩
  · exact .inr ⟨i,right i hi hj,b,hg⟩

theorem SignRules.falls (r : SignRules ms w G) (i : Fin 6) (ls : List ℕ)
    (ok : ∀ m ∈ ls, m ∈ ms ∧ m.testBit i.val = false)
    (all : ∀ m ∈ ms, m.testBit i.val = false → m ∈ ls) :
    (∃ m ∈ ls, Up w G m i) → ∃ n ∈ ls, Down w G n i := by
  rintro ⟨m,hm,hw,hg⟩
  obtain ⟨n,hn,hn',hw',hg'⟩ := r.loss m (ok m hm).1 i (ok m hm).2 hw hg
  exact ⟨n,all n hn hn',hw',hg'⟩

theorem rules1706 (r : SignRules masks1706 w G) : RingRules p1706 w G := by
  constructor
  · simpa [masks1706,p1706] using r.occupied
  · left
    exact fun hw => ⟨hw,r.f1 hw⟩
  · simpa [p1706] using r.gains 15 [5,4] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.gains 39 [4,3] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.gains 54 [3,0] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.gains 60 [0,1] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.gains 29 [1,5] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.gains 56 [0,1,2] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.gains 57 [1,2] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.pairs 56 57 [0] []
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.pairs 56 60 [2] []
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.pairs 57 60 [2] [0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.pairs 57 29 [2] [5]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.falls 5 [15,29] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.falls 4 [15,39] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.falls 3 [39,54] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.falls 0 [54,60,56] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.falls 1 [60,29,56,57] (by decide +kernel) (by decide +kernel)
  · simpa [p1706] using r.falls 2 [56,57] (by decide +kernel) (by decide +kernel)

theorem signs1706 (r : SignRules masks1706 w G) : Signs p1706 w G :=
  (rules1706 r).signs

theorem rules1723 (r : SignRules masks1723 w G) : RingRules p1723 w G := by
  constructor
  · simpa [masks1723,p1723] using r.occupied
  · right
    exact fun hw => ⟨hw,r.f1 hw⟩
  · simpa [p1723] using r.gains 29 [1,5] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.gains 15 [5,4] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.gains 39 [4,3] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.gains 54 [3,0] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.gains 60 [0,1] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.gains 50 [3,0,2] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.gains 58 [0,2] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.pairs 50 58 [3] []
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.pairs 50 54 [2] []
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.pairs 58 54 [2] [3]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.pairs 58 60 [2] [1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.falls 1 [29,60] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.falls 5 [29,15] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.falls 4 [15,39] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.falls 3 [39,54,50] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.falls 0 [54,60,50,58] (by decide +kernel) (by decide +kernel)
  · simpa [p1723] using r.falls 2 [50,58] (by decide +kernel) (by decide +kernel)

theorem signs1723 (r : SignRules masks1723 w G) : Signs p1723 w G :=
  (rules1723 r).signs

open Lean Elab Command in
run_cmd do
  for decl in #[``SignRules.gains, ``SignRules.pairs, ``SignRules.falls, ``rules1706, ``signs1706, ``rules1723, ``signs1723] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredSigns
