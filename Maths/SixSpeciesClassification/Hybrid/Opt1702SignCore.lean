import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Pure propositional deduction for host 1702. O m means positive mass.
P m i means a positive rate conditional on positive mass. Every clause
states that simultaneous falsity of all of its literals is impossible.
The specialization to real weights and rates proves each clause separately. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1702
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Masks 49 and 52 are compulsory. The remaining choices are 18 alone,
18 with 22, or 50 alone, and independently 40 alone, 40 with 42, or 56 alone. -/
def SupportShape (O : Nat → Prop) : Prop :=
  O 49 ∧ O 52 ∧ (O 18 ∨ O 50) ∧ (O 18 → O 50 → False) ∧ (O 22 → O 18) ∧
    (O 40 ∨ O 56) ∧ (O 40 → O 56 → False) ∧ (O 42 → O 40)

/-- The gain, pair, compensation and comparison clauses used by the deduction. -/
structure SignClauses (O : Nat → Prop) (P : Nat → Fin 6 → Prop) : Prop where
  occupied : (¬ O 18) → (¬ O 22) → (¬ O 40) → (¬ O 42) → (¬ O 49) → (¬ O 50) → (¬ O 52) → (¬ O 56) → False
  v180 : (¬ O 18) → (¬ P 18 0) → False
  v182 : (¬ O 18) → (¬ P 18 2) → False
  v183 : (¬ O 18) → (¬ P 18 3) → False
  v185 : (¬ O 18) → (¬ P 18 5) → False
  v220 : (¬ O 22) → (¬ P 22 0) → False
  v223 : (¬ O 22) → (¬ P 22 3) → False
  v400 : (¬ O 40) → (¬ P 40 0) → False
  v401 : (¬ O 40) → (¬ P 40 1) → False
  v402 : (¬ O 40) → (¬ P 40 2) → False
  v404 : (¬ O 40) → (¬ P 40 4) → False
  v420 : (¬ O 42) → (¬ P 42 0) → False
  v422 : (¬ O 42) → (¬ P 42 2) → False
  v424 : (¬ O 42) → (¬ P 42 4) → False
  v491 : (¬ O 49) → (¬ P 49 1) → False
  v492 : (¬ O 49) → (¬ P 49 2) → False
  v493 : (¬ O 49) → (¬ P 49 3) → False
  v500 : (¬ O 50) → (¬ P 50 0) → False
  v502 : (¬ O 50) → (¬ P 50 2) → False
  v503 : (¬ O 50) → (¬ P 50 3) → False
  v520 : (¬ O 52) → (¬ P 52 0) → False
  v521 : (¬ O 52) → (¬ P 52 1) → False
  v523 : (¬ O 52) → (¬ P 52 3) → False
  v560 : (¬ O 56) → (¬ P 56 0) → False
  v561 : (¬ O 56) → (¬ P 56 1) → False
  v562 : (¬ O 56) → (¬ P 56 2) → False
  l180 : P 18 0 → P 22 0 → P 40 0 → P 42 0 → P 50 0 → P 52 0 → P 56 0 → O 18 → False
  l400 : P 18 0 → P 22 0 → P 40 0 → P 42 0 → P 50 0 → P 52 0 → P 56 0 → O 40 → False
  l420 : P 18 0 → P 22 0 → P 40 0 → P 42 0 → P 50 0 → P 52 0 → P 56 0 → O 42 → False
  l500 : P 18 0 → P 22 0 → P 40 0 → P 42 0 → P 50 0 → P 52 0 → P 56 0 → O 50 → False
  l520 : P 18 0 → P 22 0 → P 40 0 → P 42 0 → P 50 0 → P 52 0 → P 56 0 → O 52 → False
  l560 : P 18 0 → P 22 0 → P 40 0 → P 42 0 → P 50 0 → P 52 0 → P 56 0 → O 56 → False
  l401 : P 40 1 → P 49 1 → P 52 1 → P 56 1 → O 40 → False
  l491 : P 40 1 → P 49 1 → P 52 1 → P 56 1 → O 49 → False
  l521 : P 40 1 → P 49 1 → P 52 1 → P 56 1 → O 52 → False
  l561 : P 40 1 → P 49 1 → P 52 1 → P 56 1 → O 56 → False
  l182 : P 18 2 → P 40 2 → P 42 2 → P 49 2 → P 50 2 → P 56 2 → O 18 → False
  l402 : P 18 2 → P 40 2 → P 42 2 → P 49 2 → P 50 2 → P 56 2 → O 40 → False
  l422 : P 18 2 → P 40 2 → P 42 2 → P 49 2 → P 50 2 → P 56 2 → O 42 → False
  l492 : P 18 2 → P 40 2 → P 42 2 → P 49 2 → P 50 2 → P 56 2 → O 49 → False
  l502 : P 18 2 → P 40 2 → P 42 2 → P 49 2 → P 50 2 → P 56 2 → O 50 → False
  l562 : P 18 2 → P 40 2 → P 42 2 → P 49 2 → P 50 2 → P 56 2 → O 56 → False
  l183 : P 18 3 → P 22 3 → P 49 3 → P 50 3 → P 52 3 → O 18 → False
  l493 : P 18 3 → P 22 3 → P 49 3 → P 50 3 → P 52 3 → O 49 → False
  l503 : P 18 3 → P 22 3 → P 49 3 → P 50 3 → P 52 3 → O 50 → False
  l523 : P 18 3 → P 22 3 → P 49 3 → P 50 3 → P 52 3 → O 52 → False
  l404 : P 40 4 → P 42 4 → O 40 → False
  l424 : P 40 4 → P 42 4 → O 42 → False
  l185 : P 18 5 → P 22 5 → O 18 → False
  l225 : P 18 5 → P 22 5 → O 22 → False
  c40 : O 40 → (¬ P 40 0) → (¬ P 40 1) → (¬ P 40 2) → (¬ P 40 4) → False
  c42 : O 42 → (¬ P 42 0) → (¬ P 42 2) → (¬ P 42 4) → False
  c49 : O 49 → (¬ P 49 1) → (¬ P 49 2) → (¬ P 49 3) → False
  c50 : O 50 → (¬ P 50 0) → (¬ P 50 2) → (¬ P 50 3) → False
  c56 : O 56 → (¬ P 56 0) → (¬ P 56 1) → (¬ P 56 2) → False
  p1840 : O 18 → O 40 → (¬ P 18 3) → (¬ P 18 5) → (¬ P 40 1) → (¬ P 40 4) → False
  p1842 : O 18 → O 42 → (¬ P 18 3) → (¬ P 18 5) → (¬ P 42 4) → False
  p1850 : O 18 → O 50 → (¬ P 18 5) → False
  p1856 : O 18 → O 56 → (¬ P 18 3) → (¬ P 18 5) → (¬ P 56 1) → False
  p4042 : O 40 → O 42 → (¬ P 40 1) → False
  p4049 : O 40 → O 49 → (¬ P 40 0) → (¬ P 40 4) → (¬ P 49 3) → False
  p4050 : O 40 → O 50 → (¬ P 40 1) → (¬ P 40 4) → (¬ P 50 3) → False
  p4056 : O 40 → O 56 → (¬ P 40 4) → False
  p4250 : O 42 → O 50 → (¬ P 42 4) → (¬ P 50 3) → False
  p4256 : O 42 → O 56 → (¬ P 42 4) → (¬ P 56 1) → False
  p4952 : O 49 → O 52 → (¬ P 49 2) → (¬ P 52 0) → False
  p4956 : O 49 → O 56 → (¬ P 49 3) → (¬ P 56 0) → False
  p5052 : O 50 → O 52 → (¬ P 50 2) → (¬ P 52 1) → False
  p5056 : O 50 → O 56 → (¬ P 50 3) → (¬ P 56 1) → False
  a1 : (¬ P 18 2) → False
  a2 : (¬ P 22 5) → False
  a3 : (¬ P 52 3) → False
  i1a : O 18 → O 22 → P 18 3 → (¬ P 22 3) → False
  i2a : O 40 → O 42 → P 40 0 → (¬ P 42 0) → False
  i3a : O 40 → O 42 → P 40 2 → (¬ P 42 2) → False
  f1 : O 18 → O 49 → (¬ P 18 0) → (¬ P 18 5) → False
  f2 : O 18 → O 49 → (¬ P 18 5) → (¬ P 49 1) → False
  f3 : O 18 → O 22 → O 49 → (¬ P 18 5) → (¬ P 22 0) → False
  f4 : O 40 → O 52 → (¬ P 40 2) → (¬ P 40 4) → False
  f5 : O 42 → O 49 → (¬ P 42 4) → (¬ P 49 3) → False
  f6 : O 49 → O 50 → (¬ P 49 1) → False
  f7 : O 49 → O 50 → (¬ P 50 0) → False
  f8 : O 52 → O 56 → (¬ P 56 2) → False

namespace SignClauses
variable {O : Nat → Prop} {P : Nat → Fin 6 → Prop}

private theorem at49 (r : SignClauses O P) : (¬ O 49) → False := by
  intro n49
  have h491 : P 49 1 := Classical.byContradiction (fun z => r.v491 n49 z)
  have h492 : P 49 2 := Classical.byContradiction (fun z => r.v492 n49 z)
  have h493 : P 49 3 := Classical.byContradiction (fun z => r.v493 n49 z)
  have h182 : P 18 2 := Classical.byContradiction (fun z => r.a1 z)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.a3 z)
  by_cases h40 : O 40
  · by_cases h42 : O 42
    · have h401 : P 40 1 := Classical.byContradiction (fun z => r.p4042 h40 h42 z)
      by_cases h56 : O 56
      · have h404 : P 40 4 := Classical.byContradiction (fun z => r.p4056 h40 h56 z)
        have n424 : (¬ P 42 4) := fun z => r.l404 h404 z h40
        have h561 : P 56 1 := Classical.byContradiction (fun z => r.p4256 h42 h56 n424 z)
        have n521 : (¬ P 52 1) := fun z => r.l401 h401 h491 z h561 h40
        have h52 : O 52 := Classical.byContradiction (fun z => r.v521 z n521)
        by_cases h50 : O 50
        · have h503 : P 50 3 := Classical.byContradiction (fun z => r.p4250 h42 h50 n424 z)
          by_cases h18 : O 18
          · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
            exact r.p1850 h18 h50 n185
          · have n18 : (¬ O 18) := h18
            have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
            have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
            have n223 : (¬ P 22 3) := fun z => r.l503 h183 z h493 h503 h523 h50
            have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
            exact r.v223 n22 n223
        · have n50 : (¬ O 50) := h50
          have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
          by_cases h18 : O 18
          · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
            have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
            have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
            have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
            exact r.v223 n22 n223
          · have n18 : (¬ O 18) := h18
            have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
            have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
            have n223 : (¬ P 22 3) := fun z => r.l523 h183 z h493 h503 h523 h52
            have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
            exact r.v223 n22 n223
      · have n56 : (¬ O 56) := h56
        have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
        have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
        have n521 : (¬ P 52 1) := fun z => r.l401 h401 h491 z h561 h40
        have h52 : O 52 := Classical.byContradiction (fun z => r.v521 z n521)
        by_cases h50 : O 50
        · have h502 : P 50 2 := Classical.byContradiction (fun z => r.p5052 h50 h52 z n521)
          by_cases h402 : P 40 2
          · have n422 : (¬ P 42 2) := fun z => r.l402 h182 h402 z h492 h502 h562 h40
            exact r.i3a h40 h42 h402 n422
          · have n402 : (¬ P 40 2) := h402
            have h404 : P 40 4 := Classical.byContradiction (fun z => r.f4 h40 h52 n402 z)
            have n424 : (¬ P 42 4) := fun z => r.l404 h404 z h40
            have h503 : P 50 3 := Classical.byContradiction (fun z => r.p4250 h42 h50 n424 z)
            by_cases h18 : O 18
            · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
              exact r.p1850 h18 h50 n185
            · have n18 : (¬ O 18) := h18
              have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
              have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
              have n223 : (¬ P 22 3) := fun z => r.l503 h183 z h493 h503 h523 h50
              have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
              exact r.v223 n22 n223
        · have n50 : (¬ O 50) := h50
          have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
          have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
          by_cases h402 : P 40 2
          · have n422 : (¬ P 42 2) := fun z => r.l402 h182 h402 z h492 h502 h562 h40
            exact r.i3a h40 h42 h402 n422
          · have n402 : (¬ P 40 2) := h402
            have h404 : P 40 4 := Classical.byContradiction (fun z => r.f4 h40 h52 n402 z)
            have n424 : (¬ P 42 4) := fun z => r.l404 h404 z h40
            by_cases h18 : O 18
            · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
              have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
              have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
              have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
              exact r.v223 n22 n223
            · have n18 : (¬ O 18) := h18
              have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
              have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
              have n223 : (¬ P 22 3) := fun z => r.l523 h183 z h493 h503 h523 h52
              have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
              exact r.v223 n22 n223
    · have n42 : (¬ O 42) := h42
      have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
      have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
      have h424 : P 42 4 := Classical.byContradiction (fun z => r.v424 n42 z)
      have n404 : (¬ P 40 4) := fun z => r.l404 z h424 h40
      have n56 : (¬ O 56) := fun z => r.p4056 h40 z n404
      have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
      have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
      have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
      by_cases h18 : O 18
      · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
        have n50 : (¬ O 50) := fun z => r.p1850 h18 z n185
        have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
        have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
        have n402 : (¬ P 40 2) := fun z => r.l182 h182 z h422 h492 h502 h562 h18
        have n52 : (¬ O 52) := fun z => r.f4 h40 z n402 n404
        have h521 : P 52 1 := Classical.byContradiction (fun z => r.v521 n52 z)
        have n401 : (¬ P 40 1) := fun z => r.l401 z h491 h521 h561 h40
        have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1840 h18 h40 z n185 n401 n404)
        have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
        have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
        exact r.v223 n22 n223
      · have n18 : (¬ O 18) := h18
        have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
        have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
        have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
        have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
        have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
        have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
        by_cases h50 : O 50
        · have n503 : (¬ P 50 3) := fun z => r.l503 h183 h223 h493 z h523 h50
          have h401 : P 40 1 := Classical.byContradiction (fun z => r.p4050 h40 h50 z n404 n503)
          have n521 : (¬ P 52 1) := fun z => r.l401 h401 h491 z h561 h40
          have h52 : O 52 := Classical.byContradiction (fun z => r.v521 z n521)
          have h502 : P 50 2 := Classical.byContradiction (fun z => r.p5052 h50 h52 z n521)
          have h402 : P 40 2 := Classical.byContradiction (fun z => r.f4 h40 h52 z n404)
          exact r.l402 h182 h402 h422 h492 h502 h562 h40
        · have n50 : (¬ O 50) := h50
          have h500 : P 50 0 := Classical.byContradiction (fun z => r.v500 n50 z)
          have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
          have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
          have n402 : (¬ P 40 2) := fun z => r.l402 h182 z h422 h492 h502 h562 h40
          have n52 : (¬ O 52) := fun z => r.l523 h183 h223 h493 h503 h523 z
          have h520 : P 52 0 := Classical.byContradiction (fun z => r.v520 n52 z)
          have h521 : P 52 1 := Classical.byContradiction (fun z => r.v521 n52 z)
          have n400 : (¬ P 40 0) := fun z => r.l400 h180 h220 z h420 h500 h520 h560 h40
          have n401 : (¬ P 40 1) := fun z => r.l401 z h491 h521 h561 h40
          exact r.c40 h40 n400 n401 n402 n404
  · have n40 : (¬ O 40) := h40
    have h400 : P 40 0 := Classical.byContradiction (fun z => r.v400 n40 z)
    have h401 : P 40 1 := Classical.byContradiction (fun z => r.v401 n40 z)
    have h402 : P 40 2 := Classical.byContradiction (fun z => r.v402 n40 z)
    have h404 : P 40 4 := Classical.byContradiction (fun z => r.v404 n40 z)
    by_cases h18 : O 18
    · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
      have n50 : (¬ O 50) := fun z => r.p1850 h18 z n185
      have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
      have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
      by_cases h42 : O 42
      · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
        have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
        have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
        have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
        exact r.v223 n22 n223
      · have n42 : (¬ O 42) := h42
        have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
        have n562 : (¬ P 56 2) := fun z => r.l182 h182 h402 h422 h492 h502 z h18
        have h56 : O 56 := Classical.byContradiction (fun z => r.v562 z n562)
        have n52 : (¬ O 52) := fun z => r.f8 z h56 n562
        have h521 : P 52 1 := Classical.byContradiction (fun z => r.v521 n52 z)
        have n561 : (¬ P 56 1) := fun z => r.l561 h401 h491 h521 z h56
        have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1856 h18 h56 z n185 n561)
        have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
        have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
        exact r.v223 n22 n223
    · have n18 : (¬ O 18) := h18
      have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
      have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
      have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
      have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
      have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
      have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
      by_cases h50 : O 50
      · have n503 : (¬ P 50 3) := fun z => r.l503 h183 h223 h493 z h523 h50
        by_cases h42 : O 42
        · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
          exact r.p4250 h42 h50 n424 n503
        · have n42 : (¬ O 42) := h42
          have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
          have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
          by_cases h56 : O 56
          · have h561 : P 56 1 := Classical.byContradiction (fun z => r.p5056 h50 h56 n503 z)
            have n521 : (¬ P 52 1) := fun z => r.l561 h401 h491 z h561 h56
            have h52 : O 52 := Classical.byContradiction (fun z => r.v521 z n521)
            have h502 : P 50 2 := Classical.byContradiction (fun z => r.p5052 h50 h52 z n521)
            have h562 : P 56 2 := Classical.byContradiction (fun z => r.f8 h52 h56 z)
            exact r.l502 h182 h402 h422 h492 h502 h562 h50
          · have n56 : (¬ O 56) := h56
            have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
            have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
            have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
            have n502 : (¬ P 50 2) := fun z => r.l502 h182 h402 h422 h492 z h562 h50
            have h500 : P 50 0 := Classical.byContradiction (fun z => r.c50 h50 z n502 n503)
            have n520 : (¬ P 52 0) := fun z => r.l500 h180 h220 h400 h420 h500 z h560 h50
            have h52 : O 52 := Classical.byContradiction (fun z => r.v520 z n520)
            have n521 : (¬ P 52 1) := fun z => r.l521 h401 h491 z h561 h52
            exact r.p5052 h50 h52 n502 n521
      · have n50 : (¬ O 50) := h50
        have h500 : P 50 0 := Classical.byContradiction (fun z => r.v500 n50 z)
        have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
        have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
        have n52 : (¬ O 52) := fun z => r.l523 h183 h223 h493 h503 h523 z
        have h520 : P 52 0 := Classical.byContradiction (fun z => r.v520 n52 z)
        have h521 : P 52 1 := Classical.byContradiction (fun z => r.v521 n52 z)
        by_cases h42 : O 42
        · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
          by_cases h56 : O 56
          · have n561 : (¬ P 56 1) := fun z => r.l561 h401 h491 h521 z h56
            exact r.p4256 h42 h56 n424 n561
          · have n56 : (¬ O 56) := h56
            have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
            have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
            have n420 : (¬ P 42 0) := fun z => r.l420 h180 h220 h400 z h500 h520 h560 h42
            have n422 : (¬ P 42 2) := fun z => r.l422 h182 h402 z h492 h502 h562 h42
            exact r.c42 h42 n420 n422 n424
        · have n42 : (¬ O 42) := h42
          have h56 : O 56 := Classical.byContradiction (fun z => r.occupied n18 n22 n40 n42 n49 n50 n52 z)
          have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
          have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
          have n560 : (¬ P 56 0) := fun z => r.l560 h180 h220 h400 h420 h500 h520 z h56
          have n561 : (¬ P 56 1) := fun z => r.l561 h401 h491 h521 z h56
          have n562 : (¬ P 56 2) := fun z => r.l562 h182 h402 h422 h492 h502 z h56
          exact r.c56 h56 n560 n561 n562

private theorem at52 (r : SignClauses O P) : (¬ O 52) → False := by
  intro n52
  have h520 : P 52 0 := Classical.byContradiction (fun z => r.v520 n52 z)
  have h521 : P 52 1 := Classical.byContradiction (fun z => r.v521 n52 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.v523 n52 z)
  have h182 : P 18 2 := Classical.byContradiction (fun z => r.a1 z)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  by_cases h50 : O 50
  · have h491 : P 49 1 := Classical.byContradiction (fun z => r.f6 h49 h50 z)
    have h500 : P 50 0 := Classical.byContradiction (fun z => r.f7 h49 h50 z)
    by_cases h18 : O 18
    · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
      exact r.p1850 h18 h50 n185
    · have n18 : (¬ O 18) := h18
      have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
      have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
      have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
      have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
      have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
      have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
      by_cases h40 : O 40
      · by_cases h42 : O 42
        · have h401 : P 40 1 := Classical.byContradiction (fun z => r.p4042 h40 h42 z)
          have n561 : (¬ P 56 1) := fun z => r.l401 h401 h491 h521 z h40
          have h56 : O 56 := Classical.byContradiction (fun z => r.v561 z n561)
          have h404 : P 40 4 := Classical.byContradiction (fun z => r.p4056 h40 h56 z)
          have h424 : P 42 4 := Classical.byContradiction (fun z => r.p4256 h42 h56 z n561)
          exact r.l404 h404 h424 h40
        · have n42 : (¬ O 42) := h42
          have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
          have h424 : P 42 4 := Classical.byContradiction (fun z => r.v424 n42 z)
          have n404 : (¬ P 40 4) := fun z => r.l404 z h424 h40
          have n56 : (¬ O 56) := fun z => r.p4056 h40 z n404
          have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
          have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
          have n400 : (¬ P 40 0) := fun z => r.l400 h180 h220 z h420 h500 h520 h560 h40
          have n401 : (¬ P 40 1) := fun z => r.l401 z h491 h521 h561 h40
          have h493 : P 49 3 := Classical.byContradiction (fun z => r.p4049 h40 h49 n400 n404 z)
          have h503 : P 50 3 := Classical.byContradiction (fun z => r.p4050 h40 h50 n401 n404 z)
          exact r.l493 h183 h223 h493 h503 h523 h49
      · have n40 : (¬ O 40) := h40
        have h400 : P 40 0 := Classical.byContradiction (fun z => r.v400 n40 z)
        have h401 : P 40 1 := Classical.byContradiction (fun z => r.v401 n40 z)
        have h404 : P 40 4 := Classical.byContradiction (fun z => r.v404 n40 z)
        have n561 : (¬ P 56 1) := fun z => r.l491 h401 h491 h521 z h49
        have h56 : O 56 := Classical.byContradiction (fun z => r.v561 z n561)
        have h503 : P 50 3 := Classical.byContradiction (fun z => r.p5056 h50 h56 z n561)
        have n493 : (¬ P 49 3) := fun z => r.l493 h183 h223 z h503 h523 h49
        have h560 : P 56 0 := Classical.byContradiction (fun z => r.p4956 h49 h56 n493 z)
        have n420 : (¬ P 42 0) := fun z => r.l500 h180 h220 h400 z h500 h520 h560 h50
        have h42 : O 42 := Classical.byContradiction (fun z => r.v420 z n420)
        have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
        exact r.p4256 h42 h56 n424 n561
  · have n50 : (¬ O 50) := h50
    have h500 : P 50 0 := Classical.byContradiction (fun z => r.v500 n50 z)
    have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
    have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
    by_cases h40 : O 40
    · by_cases h42 : O 42
      · have h401 : P 40 1 := Classical.byContradiction (fun z => r.p4042 h40 h42 z)
        by_cases h18 : O 18
        · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
          have h491 : P 49 1 := Classical.byContradiction (fun z => r.f2 h18 h49 n185 z)
          have n561 : (¬ P 56 1) := fun z => r.l401 h401 h491 h521 z h40
          have h56 : O 56 := Classical.byContradiction (fun z => r.v561 z n561)
          have h404 : P 40 4 := Classical.byContradiction (fun z => r.p4056 h40 h56 z)
          have h424 : P 42 4 := Classical.byContradiction (fun z => r.p4256 h42 h56 z n561)
          exact r.l404 h404 h424 h40
        · have n18 : (¬ O 18) := h18
          have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
          have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
          have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
          have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
          have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
          have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
          have n493 : (¬ P 49 3) := fun z => r.l493 h183 h223 z h503 h523 h49
          have h424 : P 42 4 := Classical.byContradiction (fun z => r.f5 h42 h49 z n493)
          have n404 : (¬ P 40 4) := fun z => r.l404 z h424 h40
          have h400 : P 40 0 := Classical.byContradiction (fun z => r.p4049 h40 h49 z n404 n493)
          have n56 : (¬ O 56) := fun z => r.p4056 h40 z n404
          have h420 : P 42 0 := Classical.byContradiction (fun z => r.i2a h40 h42 h400 z)
          have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
          exact r.l400 h180 h220 h400 h420 h500 h520 h560 h40
      · have n42 : (¬ O 42) := h42
        have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
        have h424 : P 42 4 := Classical.byContradiction (fun z => r.v424 n42 z)
        have n404 : (¬ P 40 4) := fun z => r.l404 z h424 h40
        have n56 : (¬ O 56) := fun z => r.p4056 h40 z n404
        have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
        have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
        by_cases h18 : O 18
        · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
          have h180 : P 18 0 := Classical.byContradiction (fun z => r.f1 h18 h49 z n185)
          have h491 : P 49 1 := Classical.byContradiction (fun z => r.f2 h18 h49 n185 z)
          have n401 : (¬ P 40 1) := fun z => r.l401 z h491 h521 h561 h40
          have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1840 h18 h40 z n185 n401 n404)
          by_cases h22 : O 22
          · have h223 : P 22 3 := Classical.byContradiction (fun z => r.i1a h18 h22 h183 z)
            have h220 : P 22 0 := Classical.byContradiction (fun z => r.f3 h18 h22 h49 n185 z)
            have n400 : (¬ P 40 0) := fun z => r.l180 h180 h220 z h420 h500 h520 h560 h18
            have n493 : (¬ P 49 3) := fun z => r.l183 h183 h223 z h503 h523 h18
            exact r.p4049 h40 h49 n400 n404 n493
          · have n22 : (¬ O 22) := h22
            have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
            have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
            have n400 : (¬ P 40 0) := fun z => r.l180 h180 h220 z h420 h500 h520 h560 h18
            have n493 : (¬ P 49 3) := fun z => r.l183 h183 h223 z h503 h523 h18
            exact r.p4049 h40 h49 n400 n404 n493
        · have n18 : (¬ O 18) := h18
          have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
          have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
          have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
          have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
          have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
          have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
          have n400 : (¬ P 40 0) := fun z => r.l400 h180 h220 z h420 h500 h520 h560 h40
          have n493 : (¬ P 49 3) := fun z => r.l493 h183 h223 z h503 h523 h49
          exact r.p4049 h40 h49 n400 n404 n493
    · have n40 : (¬ O 40) := h40
      have h400 : P 40 0 := Classical.byContradiction (fun z => r.v400 n40 z)
      have h401 : P 40 1 := Classical.byContradiction (fun z => r.v401 n40 z)
      have h402 : P 40 2 := Classical.byContradiction (fun z => r.v402 n40 z)
      have h404 : P 40 4 := Classical.byContradiction (fun z => r.v404 n40 z)
      by_cases h18 : O 18
      · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
        have h180 : P 18 0 := Classical.byContradiction (fun z => r.f1 h18 h49 z n185)
        have h491 : P 49 1 := Classical.byContradiction (fun z => r.f2 h18 h49 n185 z)
        have n561 : (¬ P 56 1) := fun z => r.l491 h401 h491 h521 z h49
        have h56 : O 56 := Classical.byContradiction (fun z => r.v561 z n561)
        have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1856 h18 h56 z n185 n561)
        by_cases h42 : O 42
        · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
          exact r.p4256 h42 h56 n424 n561
        · have n42 : (¬ O 42) := h42
          have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
          by_cases h22 : O 22
          · have h223 : P 22 3 := Classical.byContradiction (fun z => r.i1a h18 h22 h183 z)
            have h220 : P 22 0 := Classical.byContradiction (fun z => r.f3 h18 h22 h49 n185 z)
            have n560 : (¬ P 56 0) := fun z => r.l180 h180 h220 h400 h420 h500 h520 z h18
            have n493 : (¬ P 49 3) := fun z => r.l183 h183 h223 z h503 h523 h18
            exact r.p4956 h49 h56 n493 n560
          · have n22 : (¬ O 22) := h22
            have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
            have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
            have n560 : (¬ P 56 0) := fun z => r.l180 h180 h220 h400 h420 h500 h520 z h18
            have n493 : (¬ P 49 3) := fun z => r.l183 h183 h223 z h503 h523 h18
            exact r.p4956 h49 h56 n493 n560
      · have n18 : (¬ O 18) := h18
        have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
        have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
        have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
        have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
        have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
        have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
        have n493 : (¬ P 49 3) := fun z => r.l493 h183 h223 z h503 h523 h49
        by_cases h42 : O 42
        · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
          exact r.f5 h42 h49 n424 n493
        · have n42 : (¬ O 42) := h42
          have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
          have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
          by_cases h56 : O 56
          · have n560 : (¬ P 56 0) := fun z => r.l560 h180 h220 h400 h420 h500 h520 z h56
            exact r.p4956 h49 h56 n493 n560
          · have n56 : (¬ O 56) := h56
            have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
            have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
            have n491 : (¬ P 49 1) := fun z => r.l491 h401 z h521 h561 h49
            have n492 : (¬ P 49 2) := fun z => r.l492 h182 h402 h422 z h502 h562 h49
            exact r.c49 h49 n491 n492 n493

private theorem first (r : SignClauses O P) : (¬ O 18) → (¬ O 50) → False := by
  intro n18 n50
  have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
  have h182 : P 18 2 := Classical.byContradiction (fun z => r.v182 n18 z)
  have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
  have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
  have h500 : P 50 0 := Classical.byContradiction (fun z => r.v500 n50 z)
  have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
  have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.a3 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have h52 : O 52 := Classical.byContradiction (fun z => (at52 r) z)
  have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
  have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
  have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
  have n493 : (¬ P 49 3) := fun z => r.l493 h183 h223 z h503 h523 h49
  by_cases h40 : O 40
  · by_cases h42 : O 42
    · have h424 : P 42 4 := Classical.byContradiction (fun z => r.f5 h42 h49 z n493)
      have n404 : (¬ P 40 4) := fun z => r.l404 z h424 h40
      have h400 : P 40 0 := Classical.byContradiction (fun z => r.p4049 h40 h49 z n404 n493)
      have n56 : (¬ O 56) := fun z => r.p4056 h40 z n404
      have h420 : P 42 0 := Classical.byContradiction (fun z => r.i2a h40 h42 h400 z)
      have h402 : P 40 2 := Classical.byContradiction (fun z => r.f4 h40 h52 z n404)
      have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
      have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
      have n520 : (¬ P 52 0) := fun z => r.l400 h180 h220 h400 h420 h500 z h560 h40
      have h492 : P 49 2 := Classical.byContradiction (fun z => r.p4952 h49 h52 z n520)
      have h422 : P 42 2 := Classical.byContradiction (fun z => r.i3a h40 h42 h402 z)
      exact r.l402 h182 h402 h422 h492 h502 h562 h40
    · have n42 : (¬ O 42) := h42
      have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
      have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
      have h424 : P 42 4 := Classical.byContradiction (fun z => r.v424 n42 z)
      have n404 : (¬ P 40 4) := fun z => r.l404 z h424 h40
      have h400 : P 40 0 := Classical.byContradiction (fun z => r.p4049 h40 h49 z n404 n493)
      have n56 : (¬ O 56) := fun z => r.p4056 h40 z n404
      have h402 : P 40 2 := Classical.byContradiction (fun z => r.f4 h40 h52 z n404)
      have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
      have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
      have n520 : (¬ P 52 0) := fun z => r.l400 h180 h220 h400 h420 h500 z h560 h40
      have n492 : (¬ P 49 2) := fun z => r.l402 h182 h402 h422 z h502 h562 h40
      exact r.p4952 h49 h52 n492 n520
  · have n40 : (¬ O 40) := h40
    have h400 : P 40 0 := Classical.byContradiction (fun z => r.v400 n40 z)
    have h402 : P 40 2 := Classical.byContradiction (fun z => r.v402 n40 z)
    have h404 : P 40 4 := Classical.byContradiction (fun z => r.v404 n40 z)
    by_cases h42 : O 42
    · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
      exact r.f5 h42 h49 n424 n493
    · have n42 : (¬ O 42) := h42
      have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
      have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
      by_cases h56 : O 56
      · have h560 : P 56 0 := Classical.byContradiction (fun z => r.p4956 h49 h56 n493 z)
        have h562 : P 56 2 := Classical.byContradiction (fun z => r.f8 h52 h56 z)
        have n520 : (¬ P 52 0) := fun z => r.l520 h180 h220 h400 h420 h500 z h560 h52
        have n492 : (¬ P 49 2) := fun z => r.l492 h182 h402 h422 z h502 h562 h49
        exact r.p4952 h49 h52 n492 n520
      · have n56 : (¬ O 56) := h56
        have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
        have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
        have n520 : (¬ P 52 0) := fun z => r.l520 h180 h220 h400 h420 h500 z h560 h52
        have n492 : (¬ P 49 2) := fun z => r.l492 h182 h402 h422 z h502 h562 h49
        exact r.p4952 h49 h52 n492 n520

private theorem excludeA (r : SignClauses O P) : O 18 → O 50 → False := by
  intro h18 h50
  have h185 : P 18 5 := Classical.byContradiction (fun z => r.p1850 h18 h50 z)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  exact r.l185 h185 h225 h18

private theorem forceA (r : SignClauses O P) : O 22 → (¬ O 18) → False := by
  intro h22 n18
  have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
  have n225 : (¬ P 22 5) := fun z => r.l225 h185 z h22
  exact r.a2 n225

private theorem second (r : SignClauses O P) : (¬ O 40) → (¬ O 56) → False := by
  intro n40 n56
  have h400 : P 40 0 := Classical.byContradiction (fun z => r.v400 n40 z)
  have h401 : P 40 1 := Classical.byContradiction (fun z => r.v401 n40 z)
  have h402 : P 40 2 := Classical.byContradiction (fun z => r.v402 n40 z)
  have h404 : P 40 4 := Classical.byContradiction (fun z => r.v404 n40 z)
  have h560 : P 56 0 := Classical.byContradiction (fun z => r.v560 n56 z)
  have h561 : P 56 1 := Classical.byContradiction (fun z => r.v561 n56 z)
  have h562 : P 56 2 := Classical.byContradiction (fun z => r.v562 n56 z)
  have h182 : P 18 2 := Classical.byContradiction (fun z => r.a1 z)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.a3 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have h52 : O 52 := Classical.byContradiction (fun z => (at52 r) z)
  by_cases h18 : O 18
  · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
    have n50 : (¬ O 50) := fun z => r.p1850 h18 z n185
    have h180 : P 18 0 := Classical.byContradiction (fun z => r.f1 h18 h49 z n185)
    have h500 : P 50 0 := Classical.byContradiction (fun z => r.v500 n50 z)
    have h502 : P 50 2 := Classical.byContradiction (fun z => r.v502 n50 z)
    have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
    by_cases h42 : O 42
    · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
      have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
      have h493 : P 49 3 := Classical.byContradiction (fun z => r.f5 h42 h49 n424 z)
      have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
      have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
      exact r.v223 n22 n223
    · have n42 : (¬ O 42) := h42
      have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
      have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
      have n492 : (¬ P 49 2) := fun z => r.l182 h182 h402 h422 z h502 h562 h18
      have h520 : P 52 0 := Classical.byContradiction (fun z => r.p4952 h49 h52 n492 z)
      have n220 : (¬ P 22 0) := fun z => r.l180 h180 z h400 h420 h500 h520 h560 h18
      have n22 : (¬ O 22) := fun z => r.f3 h18 z h49 n185 n220
      exact r.v220 n22 n220
  · have n18 : (¬ O 18) := h18
    have h180 : P 18 0 := Classical.byContradiction (fun z => r.v180 n18 z)
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
    have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
    have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
    have h50 : O 50 := Classical.byContradiction (fun z => (first r) n18 z)
    have h220 : P 22 0 := Classical.byContradiction (fun z => r.v220 n22 z)
    have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
    have h491 : P 49 1 := Classical.byContradiction (fun z => r.f6 h49 h50 z)
    have h500 : P 50 0 := Classical.byContradiction (fun z => r.f7 h49 h50 z)
    have n521 : (¬ P 52 1) := fun z => r.l491 h401 h491 z h561 h49
    have h502 : P 50 2 := Classical.byContradiction (fun z => r.p5052 h50 h52 z n521)
    by_cases h42 : O 42
    · have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
      have h503 : P 50 3 := Classical.byContradiction (fun z => r.p4250 h42 h50 n424 z)
      have h493 : P 49 3 := Classical.byContradiction (fun z => r.f5 h42 h49 n424 z)
      exact r.l493 h183 h223 h493 h503 h523 h49
    · have n42 : (¬ O 42) := h42
      have h420 : P 42 0 := Classical.byContradiction (fun z => r.v420 n42 z)
      have h422 : P 42 2 := Classical.byContradiction (fun z => r.v422 n42 z)
      have n520 : (¬ P 52 0) := fun z => r.l500 h180 h220 h400 h420 h500 z h560 h50
      have n492 : (¬ P 49 2) := fun z => r.l492 h182 h402 h422 z h502 h562 h49
      exact r.p4952 h49 h52 n492 n520

private theorem excludeB (r : SignClauses O P) : O 40 → O 56 → False := by
  intro h40 h56
  have h404 : P 40 4 := Classical.byContradiction (fun z => r.p4056 h40 h56 z)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.a3 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have n424 : (¬ P 42 4) := fun z => r.l404 h404 z h40
  have h42 : O 42 := Classical.byContradiction (fun z => r.v424 z n424)
  have h493 : P 49 3 := Classical.byContradiction (fun z => r.f5 h42 h49 n424 z)
  by_cases h50 : O 50
  · have h503 : P 50 3 := Classical.byContradiction (fun z => r.p4250 h42 h50 n424 z)
    have n18 : (¬ O 18) := fun z => (excludeA r) z h50
    have n22 : (¬ O 22) := fun z => (forceA r) z n18
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
    have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
    exact r.l493 h183 h223 h493 h503 h523 h49
  · have n50 : (¬ O 50) := h50
    have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
    have h18 : O 18 := Classical.byContradiction (fun z => (first r) z n50)
    have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
    have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
    have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
    exact r.v223 n22 n223

private theorem forceB (r : SignClauses O P) : O 42 → (¬ O 40) → False := by
  intro h42 n40
  have h404 : P 40 4 := Classical.byContradiction (fun z => r.v404 n40 z)
  have n424 : (¬ P 42 4) := fun z => r.l424 h404 z h42
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.a3 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have h493 : P 49 3 := Classical.byContradiction (fun z => r.f5 h42 h49 n424 z)
  by_cases h50 : O 50
  · have h503 : P 50 3 := Classical.byContradiction (fun z => r.p4250 h42 h50 n424 z)
    have n18 : (¬ O 18) := fun z => (excludeA r) z h50
    have n22 : (¬ O 22) := fun z => (forceA r) z n18
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
    have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
    exact r.l493 h183 h223 h493 h503 h523 h49
  · have n50 : (¬ O 50) := h50
    have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
    have h18 : O 18 := Classical.byContradiction (fun z => (first r) z n50)
    have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
    have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
    have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
    exact r.v223 n22 n223

private theorem gain180 (r : SignClauses O P) : (¬ P 18 0) → False := by
  intro n180
  have h18 : O 18 := Classical.byContradiction (fun z => r.v180 z n180)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
  exact r.f1 h18 h49 n180 n185

private theorem gain220 (r : SignClauses O P) : (¬ P 22 0) → False := by
  intro n220
  have h22 : O 22 := Classical.byContradiction (fun z => r.v220 z n220)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have h18 : O 18 := Classical.byContradiction (fun z => (forceA r) h22 z)
  have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
  exact r.f3 h18 h22 h49 n185 n220

private theorem gain491 (r : SignClauses O P) : (¬ P 49 1) → False := by
  intro n491
  have h49 : O 49 := Classical.byContradiction (fun z => r.v491 z n491)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have n50 : (¬ O 50) := fun z => r.f6 h49 z n491
  have h18 : O 18 := Classical.byContradiction (fun z => (first r) z n50)
  have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
  exact r.f2 h18 h49 n185 n491

private theorem gain500 (r : SignClauses O P) : (¬ P 50 0) → False := by
  intro n500
  have h50 : O 50 := Classical.byContradiction (fun z => r.v500 z n500)
  have n49 : (¬ O 49) := fun z => r.f7 z h50 n500
  exact (at49 r) n49

private theorem gain402 (r : SignClauses O P) : (¬ P 40 2) → False := by
  intro n402
  have h40 : O 40 := Classical.byContradiction (fun z => r.v402 z n402)
  have h225 : P 22 5 := Classical.byContradiction (fun z => r.a2 z)
  have h523 : P 52 3 := Classical.byContradiction (fun z => r.a3 z)
  have h49 : O 49 := Classical.byContradiction (fun z => (at49 r) z)
  have h52 : O 52 := Classical.byContradiction (fun z => (at52 r) z)
  have h404 : P 40 4 := Classical.byContradiction (fun z => r.f4 h40 h52 n402 z)
  have n424 : (¬ P 42 4) := fun z => r.l404 h404 z h40
  have h42 : O 42 := Classical.byContradiction (fun z => r.v424 z n424)
  have h493 : P 49 3 := Classical.byContradiction (fun z => r.f5 h42 h49 n424 z)
  by_cases h18 : O 18
  · have n185 : (¬ P 18 5) := fun z => r.l185 z h225 h18
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.p1842 h18 h42 z n185 n424)
    have n50 : (¬ O 50) := fun z => r.p1850 h18 z n185
    have h503 : P 50 3 := Classical.byContradiction (fun z => r.v503 n50 z)
    have n223 : (¬ P 22 3) := fun z => r.l183 h183 z h493 h503 h523 h18
    have n22 : (¬ O 22) := fun z => r.i1a h18 z h183 n223
    exact r.v223 n22 n223
  · have n18 : (¬ O 18) := h18
    have h183 : P 18 3 := Classical.byContradiction (fun z => r.v183 n18 z)
    have h185 : P 18 5 := Classical.byContradiction (fun z => r.v185 n18 z)
    have n22 : (¬ O 22) := fun z => r.l225 h185 h225 z
    have h50 : O 50 := Classical.byContradiction (fun z => (first r) n18 z)
    have h223 : P 22 3 := Classical.byContradiction (fun z => r.v223 n22 z)
    have n503 : (¬ P 50 3) := fun z => r.l493 h183 h223 h493 z h523 h49
    exact r.p4250 h42 h50 n424 n503

private theorem gain422 (r : SignClauses O P) : (¬ P 42 2) → False := by
  intro n422
  have h42 : O 42 := Classical.byContradiction (fun z => r.v422 z n422)
  have h40 : O 40 := Classical.byContradiction (fun z => (forceB r) h42 z)
  have h402 : P 40 2 := Classical.byContradiction (fun z => (gain402 r) z)
  exact r.i3a h40 h42 h402 n422

private theorem gain562 (r : SignClauses O P) : (¬ P 56 2) → False := by
  intro n562
  have h56 : O 56 := Classical.byContradiction (fun z => r.v562 z n562)
  have n52 : (¬ O 52) := fun z => r.f8 z h56 n562
  exact (at52 r) n52

theorem shape (r : SignClauses O P) : SupportShape O :=
  ⟨Classical.byContradiction (at49 r), Classical.byContradiction (at52 r),
   Classical.byContradiction (fun h => first r (fun a => h (.inl a)) (fun b => h (.inr b))),
   excludeA r, fun a => Classical.byContradiction (forceA r a),
   Classical.byContradiction (fun h => second r (fun a => h (.inl a)) (fun b => h (.inr b))),
   excludeB r, fun a => Classical.byContradiction (forceB r a)⟩

theorem conclusion (r : SignClauses O P) :
    O 49 ∧ P 18 0 ∧ P 22 0 ∧ P 49 1 ∧ P 50 0 ∧ P 40 2 ∧ P 42 2 ∧ P 56 2 :=
  ⟨Classical.byContradiction (at49 r),
   Classical.byContradiction (gain180 r),
   Classical.byContradiction (gain220 r),
   Classical.byContradiction (gain491 r),
   Classical.byContradiction (gain500 r),
   Classical.byContradiction (gain402 r),
   Classical.byContradiction (gain422 r),
   Classical.byContradiction (gain562 r)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``shape, ``conclusion] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end SignClauses
end Maths.SixSpeciesClassification.Hybrid.Opt1702
