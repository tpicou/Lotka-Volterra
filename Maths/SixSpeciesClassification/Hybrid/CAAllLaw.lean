import Maths.SixSpeciesClassification.Hybrid.CAExclusion

namespace Maths.SixSpeciesClassification.Hybrid.CAAll
open CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Nine canonical faces for 1832. All entries of a local state are populations.
The pair and single gains are the only sign assumptions on missing rates. -/

def upper : List ℕ := [22,23,54]
def last : List ℕ := [44,45,46,60]
def masks : List ℕ := [43,51,22,23,54,44,45,46,60]

def idx : Species → ℕ
  | A => 1
  | B => 3
  | C => 4
  | D => 0
  | E => 2
  | F => 5

def bit (s : ℕ) (i : Species) : Bool := s.testBit (idx i)

def dot (w : ℕ → ℝ) (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | s::ss => w s * f s + dot w f ss

def wt (w : ℕ → ℝ) (ss : List ℕ) := dot w (fun _ => 1) ss

def avg (w : ℕ → ℝ) (x : ℕ → Pop) (ss : List ℕ) : Pop :=
  fun i => dot w (fun m => x m i) ss / wt w ss

structure Faces (p : Parameters) (w : ℕ → ℝ) (x : ℕ → Pop) : Prop where
  nn : ∀ m ∈ masks, 0 ≤ w m
  mass : 0 < wt w masks
  live : ∀ m ∈ masks, 0 < w m → ∀ i, bit m i = true → 0 < x m i ∧ rate p (x m) i = 0
  off : ∀ m ∈ masks, 0 < w m → ∀ i, bit m i = false → x m i = 0
  gain : ∀ m ∈ masks, 0 < w m → ∃ i, 0 < rate p (x m) i
  pair : ∀ m ∈ masks, ∀ n ∈ masks, m ≠ n → 0 < w m → 0 < w n →
    (∃ i, bit m i = false ∧ bit n i = true ∧ 0 < rate p (x m) i) ∨
    (∃ i, bit n i = false ∧ bit m i = true ∧ 0 < rate p (x n) i)

structure Bad (p : Parameters) (w : ℕ → ℝ) (x : ℕ → Pop) : Prop extends Faces p w x where
  mean : ∀ i, dot w (fun m => rate p (x m) i) masks ≤ 0

variable {p : Parameters} {w : ℕ → ℝ} {x : ℕ → Pop}

abbrev Block (ss : List ℕ) := ∀ m ∈ ss, m ∈ masks

theorem up_sub : Block upper := by decide +kernel
theorem last_sub : Block last := by decide +kernel

theorem wt_cons (m : ℕ) (ms : List ℕ) : wt w (m::ms) = w m + wt w ms := by
  simp only [wt,dot,mul_one]

theorem dot_add (ss : List ℕ) (f g : ℕ → ℝ) :
    dot w (fun m => f m + g m) ss = dot w f ss + dot w g ss := by
  induction ss with
  | nil => simp [dot]
  | cons m ms ih => rw [dot,dot,dot,ih]; ring

theorem dot_sub (ss : List ℕ) (f g : ℕ → ℝ) :
    dot w (fun m => f m - g m) ss = dot w f ss - dot w g ss := by
  induction ss with
  | nil => simp [dot]
  | cons m ms ih => rw [dot,dot,dot,ih]; ring

theorem dot_mul (ss : List ℕ) (b : ℝ) (f : ℕ → ℝ) :
    dot w (fun m => b * f m) ss = b * dot w f ss := by
  induction ss with
  | nil => simp [dot]
  | cons m ms ih => rw [dot,dot,ih]; ring

theorem dot_const (ss : List ℕ) (b : ℝ) :
    dot w (fun _ => b) ss = wt w ss * b := by
  induction ss with
  | nil => simp [dot,wt]
  | cons m ms ih => rw [dot,wt_cons,ih]; ring

namespace Faces

variable {ss : List ℕ}

theorem wn (h : Faces p w x) (b : Block ss) : 0 ≤ wt w ss := by
  induction ss with
  | nil => exact le_rfl
  | cons m ms ih =>
    rw [wt_cons]
    exact add_nonneg (h.nn m (b m (.head _))) (ih (fun i hi => b i (.tail _ hi)))

theorem cancel (h : Faces p w x) (b : Block ss) (e : wt w ss = 0)
    (f : ℕ → ℝ) : dot w f ss = 0 := by
  induction ss with
  | nil => rfl
  | cons m ms ih =>
    have a := h.nn m (b m (.head _))
    have c : Block ms := fun i hi => b i (.tail _ hi)
    have d := h.wn c
    rw [wt_cons] at e
    rw [dot,ih c (by linarith only [a,d,e]),show w m = 0 by linarith only [a,d,e],
      zero_mul,zero_add]

theorem pop (h : Faces p w x) (b : Block ss) (i : Species) :
    wt w ss * avg w x ss i = dot w (fun m => x m i) ss := by
  unfold avg
  rcases (h.wn b).eq_or_lt with e|t
  · rw [h.cancel b e.symm,← e,zero_mul]
  · exact mul_div_cancel₀ _ t.ne'

theorem row (h : Faces p w x) (b : Block ss) (i : Species) :
    wt w ss * rate p (avg w x ss) i = dot w (fun m => rate p (x m) i) ss := by
  have e (j : Species) (c : ℝ) :
      wt w ss * (c * avg w x ss j) = c * dot w (fun m => x m j) ss := by
    rw [mul_left_comm,h.pop b]
  cases i <;> simp only [rate,dot_sub,dot_add,dot_mul,dot_const,mul_sub,mul_add,e,h.pop b]

end Faces

open Lean Elab Command in
run_cmd do
  for decl in #[``up_sub, ``last_sub, ``wt_cons, ``dot_add, ``dot_sub, ``dot_mul, ``dot_const, ``Faces.wn, ``Faces.cancel, ``Faces.pop, ``Faces.row] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
