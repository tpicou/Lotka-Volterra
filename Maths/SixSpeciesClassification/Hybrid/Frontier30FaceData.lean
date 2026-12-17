import Maths.SixSpeciesClassification.Hybrid.Frontier30Core

/-! Normalized growth rates, actual resident equations and mixtures.
Only occupied faces require strictly positive resident populations.
Each coefficient is allowed to vanish independently subject to the
two indicated products. Weights outside the listed masks are ignored. -/
namespace Maths.SixSpeciesClassification.Hybrid.Frontier30
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Pop := Fin 6 → ℝ

structure Params where
  a : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  p : ℝ
  ε : ℝ
  ν : ℝ
  a0 : 0 ≤ a
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  f0 : 0 ≤ f
  h0 : 0 ≤ h
  i0 : 0 ≤ i
  j0 : 0 ≤ j
  k0 : 0 ≤ k
  l0 : 0 ≤ l
  m0 : 0 ≤ m
  n0 : 0 ≤ n
  o0 : 0 ≤ o
  p0 : 0 ≤ p
  ε0 : 0 ≤ ε
  ν0 : 0 ≤ ν
  cv : c*ν = 0
  pe : p*ε = 0

def g0 (p : Params) (v : Pop) := 1-v 0 + p.a*(1-v 2) + p.c*(v 3-1) + p.d*(1-v 5)
def g1 (p : Params) (v : Pop) := 1-v 1 + p.e*(v 5-1)
def g2 (p : Params) (v : Pop) := 1-v 2 + p.f*(v 0-1) + p.h*(1-v 5)
def g3 (p : Params) (v : Pop) :=
  1-v 3 + p.i*(1-v 1) + p.ν*(v 2-1) + p.j*(1-v 4) + p.k*(1-v 5)
def g4 (p : Params) (v : Pop) := 1-v 4 + p.ε*(v 1-1) + p.l*(v 3-1)
def g5 (p : Params) (v : Pop) :=
  1-v 5 + p.m*(1-v 1) + p.n*(v 2-1) + p.o*(v 3-1) + p.p*(v 4-1)

/-- Coordinate-normalized per capita growth at a population vector v.
The positive equilibrium is the vector of ones. -/
def growth (p : Params) (v : Pop) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => g0 p v
  | 1 => g1 p v
  | 2 => g2 p v
  | 3 => g3 p v
  | 4 => g4 p v
  | _ => g5 p v

def masks : List ℕ := [24,25,28,29,56,57,60,37,38,42,43]

def lowerTotal (f : ℕ → ℝ) : ℝ := f 24 + f 25 + f 28 + f 29 + f 56 + f 57 + f 60

def total (f : ℕ → ℝ) : ℝ := lowerTotal f + f 37 + f 38 + f 42 + f 43

structure Faces (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) : Prop where
  nn : ∀ m ∈ masks, 0 ≤ w m
  mass : 0 < total w
  absent : ∀ m ∈ masks, ∀ i : Fin 6, m.testBit i.val = false → x m i = 0
  resident : ∀ m ∈ masks, ∀ i : Fin 6, m.testBit i.val = true → growth p (x m) i = 0
  live : ∀ m ∈ masks, 0 < w m → ∀ i : Fin 6, m.testBit i.val = true → 0 < x m i
  mean : ∀ i, total (fun m => w m * growth p (x m) i) ≤ 0

/-- Unnormalized totals of populations s and rates r for any collection
of formal faces resident on 3,4 and absent on 1. -/
structure Lower (p : Params) (α : ℝ) (s r : Pop) : Prop where
  nn : 0 ≤ α
  nonneg : ∀ i, 0 ≤ s i
  empty : α = 0 → ∀ i, s i = 0
  live : 0 < α → 0 < s 3 ∧ 0 < s 4
  mean0 : r 0 = α-s 0 + p.a*(α-s 2) + p.c*(s 3-α) + p.d*(α-s 5)
  mean1 : r 1 = α + p.e*(s 5-α)
  mean2 : r 2 = α-s 2 + p.f*(s 0-α) + p.h*(α-s 5)
  mean3 : r 3 = 0
  mean4 : r 4 = 0
  mean5 : r 5 = α-s 5 + p.m*α + p.n*(s 2-α) + p.o*(s 3-α) + p.p*(s 4-α)
  res3 : s 3-α + p.j*(s 4-α) = p.i*α + p.k*(α-s 5) - p.ν*(α-s 2)
  res4 : s 4-α = p.l*(s 3-α) - p.ε*α

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Lower.add {α β : ℝ} {s t r u : Pop}
    (A : Lower p α s r) (B : Lower p β t u) :
    Lower p (α+β) (fun i => s i + t i) (fun i => r i + u i) := by
  refine ⟨add_nonneg A.nn B.nn,fun i => add_nonneg (A.nonneg i) (B.nonneg i),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h i
    have ha : α = 0 := by linarith only [A.nn,B.nn,h]
    have hb : β = 0 := by linarith only [A.nn,B.nn,h]
    rw [A.empty ha i,B.empty hb i,add_zero]
  · intro h
    rcases A.nn.eq_or_lt with ha | ha
    · obtain ⟨b3,b4⟩ := B.live (by linarith only [ha,h])
      exact ⟨add_pos_of_nonneg_of_pos (A.nonneg 3) b3,
        add_pos_of_nonneg_of_pos (A.nonneg 4) b4⟩
    · obtain ⟨a3,a4⟩ := A.live ha
      exact ⟨add_pos_of_pos_of_nonneg a3 (B.nonneg 3),
        add_pos_of_pos_of_nonneg a4 (B.nonneg 4)⟩
  · linarith only [A.mean0,B.mean0]
  · linarith only [A.mean1,B.mean1]
  · linarith only [A.mean2,B.mean2]
  · linarith only [A.mean3,B.mean3]
  · linarith only [A.mean4,B.mean4]
  · linarith only [A.mean5,B.mean5]
  · linarith only [A.res3,B.res3]
  · linarith only [A.res4,B.res4]

theorem Faces.term (h : Faces p w x) (m : ℕ) (hm : m ∈ masks) (i : Fin 6) :
    0 ≤ w m * x m i := by
  rcases (h.nn m hm).eq_or_lt with hw | hw
  · rw [← hw,zero_mul]
  cases hi : m.testBit i.val with
  | false => rw [h.absent m hm i hi,mul_zero]
  | true => exact (mul_pos hw (h.live m hm hw i hi)).le

theorem Faces.single (h : Faces p w x) (m : ℕ) (hm : m ∈ masks)
    (f1 : m.testBit 1 = false) (f3 : m.testBit 3 = true) (f4 : m.testBit 4 = true) :
    Lower p (w m) (fun i => w m * x m i) (fun i => w m * growth p (x m) i) := by
  have a1 := h.absent m hm 1 f1
  have a3 : g3 p (x m) = 0 := h.resident m hm 3 f3
  have a4 : g4 p (x m) = 0 := h.resident m hm 4 f4
  refine ⟨h.nn m hm,h.term m hm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hz i
    rw [hz,zero_mul]
  · intro hp
    exact ⟨mul_pos hp (h.live m hm hp 3 f3),mul_pos hp (h.live m hm hp 4 f4)⟩
  · change w m * g0 p (x m) = _
    rw [g0]
    ring
  · change w m * g1 p (x m) = _
    rw [g1,a1]
    ring
  · change w m * g2 p (x m) = _
    rw [g2]
    ring
  · rw [h.resident m hm 3 f3,mul_zero]
  · rw [h.resident m hm 4 f4,mul_zero]
  · change w m * g5 p (x m) = _
    rw [g5,a1]
    ring
  · rw [g3,a1] at a3
    linarith only [congrArg (fun t => w m*t) a3]
  · rw [g4,a1] at a4
    linarith only [congrArg (fun t => w m*t) a4]

def S (w : ℕ → ℝ) (x : ℕ → Pop) (i : Fin 6) := lowerTotal (fun m => w m * x m i)

def rates (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) (i : Fin 6) :=
  lowerTotal (fun m => w m * growth p (x m) i)

theorem Faces.aggregate (h : Faces p w x) : Lower p (lowerTotal w) (S w x) (rates p w x) := by
  have s24 := h.single 24 (by decide +kernel) rfl rfl rfl
  have s25 := h.single 25 (by decide +kernel) rfl rfl rfl
  have s28 := h.single 28 (by decide +kernel) rfl rfl rfl
  have s29 := h.single 29 (by decide +kernel) rfl rfl rfl
  have s56 := h.single 56 (by decide +kernel) rfl rfl rfl
  have s57 := h.single 57 (by decide +kernel) rfl rfl rfl
  have s60 := h.single 60 (by decide +kernel) rfl rfl rfl
  exact (((((s24.add s25).add s28).add s29).add s56).add s57).add s60

open Lean Elab Command in
run_cmd do
  for decl in #[``Lower.add, ``Faces.term, ``Faces.single, ``Faces.aggregate] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Frontier30
