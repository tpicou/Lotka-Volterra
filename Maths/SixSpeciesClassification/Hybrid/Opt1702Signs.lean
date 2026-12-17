import Maths.SixSpeciesClassification.Hybrid.Opt1702Facts
import Maths.SixSpeciesClassification.Hybrid.Opt1702SignCore

/-! Apply the purely propositional proof to growth rates and weights.
P m i abbreviates the conditional gain 0 < w m → 0 < G m i.
Every comparison below uses masks and species in their original order. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1702
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

variable {w : ℕ → ℝ} {G : ℕ → Fin 6 → ℝ}

/-- If every occupied missing face has a strict gain for species i, then no
such face is occupied. An actual negative rate contradicts a strict gain. -/
theorem SignRules.stop (r : SignRules w G) (i : Fin 6)
    (all : ∀ m ∈ signMasks, m.testBit i.val = false → 0 < w m → 0 < G m i) :
    ∀ m ∈ signMasks, m.testBit i.val = false → ¬ 0 < w m := by
  intro m hm hi hw
  obtain ⟨n,hn,hj,wn,neg⟩ := r.loss m hm i hi hw (all m hm hi hw)
  exact (all n hn hj wn).not_gt neg

private theorem no0 (r : SignRules w G)
    (h180 : 0 < w 18 → 0 < G 18 0)
    (h220 : 0 < w 22 → 0 < G 22 0)
    (h400 : 0 < w 40 → 0 < G 40 0)
    (h420 : 0 < w 42 → 0 < G 42 0)
    (h500 : 0 < w 50 → 0 < G 50 0)
    (h520 : 0 < w 52 → 0 < G 52 0)
    (h560 : 0 < w 56 → 0 < G 56 0) :
    ∀ m ∈ signMasks, m.testBit 0 = false → ¬ 0 < w m := by
  apply r.stop 0
  intro m hm hi
  have all : ∀ t ∈ signMasks, t.testBit 0 = false → t = 18 ∨ t = 22 ∨ t = 40 ∨ t = 42 ∨ t = 50 ∨ t = 52 ∨ t = 56 := by decide +kernel
  rcases all m hm hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h180
  · exact h220
  · exact h400
  · exact h420
  · exact h500
  · exact h520
  · exact h560

private theorem no1 (r : SignRules w G)
    (h401 : 0 < w 40 → 0 < G 40 1)
    (h491 : 0 < w 49 → 0 < G 49 1)
    (h521 : 0 < w 52 → 0 < G 52 1)
    (h561 : 0 < w 56 → 0 < G 56 1) :
    ∀ m ∈ signMasks, m.testBit 1 = false → ¬ 0 < w m := by
  apply r.stop 1
  intro m hm hi
  have all : ∀ t ∈ signMasks, t.testBit 1 = false → t = 40 ∨ t = 49 ∨ t = 52 ∨ t = 56 := by decide +kernel
  rcases all m hm hi with rfl | rfl | rfl | rfl
  · exact h401
  · exact h491
  · exact h521
  · exact h561

private theorem no2 (r : SignRules w G)
    (h182 : 0 < w 18 → 0 < G 18 2)
    (h402 : 0 < w 40 → 0 < G 40 2)
    (h422 : 0 < w 42 → 0 < G 42 2)
    (h492 : 0 < w 49 → 0 < G 49 2)
    (h502 : 0 < w 50 → 0 < G 50 2)
    (h562 : 0 < w 56 → 0 < G 56 2) :
    ∀ m ∈ signMasks, m.testBit 2 = false → ¬ 0 < w m := by
  apply r.stop 2
  intro m hm hi
  have all : ∀ t ∈ signMasks, t.testBit 2 = false → t = 18 ∨ t = 40 ∨ t = 42 ∨ t = 49 ∨ t = 50 ∨ t = 56 := by decide +kernel
  rcases all m hm hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h182
  · exact h402
  · exact h422
  · exact h492
  · exact h502
  · exact h562

private theorem no3 (r : SignRules w G)
    (h183 : 0 < w 18 → 0 < G 18 3)
    (h223 : 0 < w 22 → 0 < G 22 3)
    (h493 : 0 < w 49 → 0 < G 49 3)
    (h503 : 0 < w 50 → 0 < G 50 3)
    (h523 : 0 < w 52 → 0 < G 52 3) :
    ∀ m ∈ signMasks, m.testBit 3 = false → ¬ 0 < w m := by
  apply r.stop 3
  intro m hm hi
  have all : ∀ t ∈ signMasks, t.testBit 3 = false → t = 18 ∨ t = 22 ∨ t = 49 ∨ t = 50 ∨ t = 52 := by decide +kernel
  rcases all m hm hi with rfl | rfl | rfl | rfl | rfl
  · exact h183
  · exact h223
  · exact h493
  · exact h503
  · exact h523

private theorem no4 (r : SignRules w G)
    (h404 : 0 < w 40 → 0 < G 40 4)
    (h424 : 0 < w 42 → 0 < G 42 4) :
    ∀ m ∈ signMasks, m.testBit 4 = false → ¬ 0 < w m := by
  apply r.stop 4
  intro m hm hi
  have all : ∀ t ∈ signMasks, t.testBit 4 = false → t = 40 ∨ t = 42 := by decide +kernel
  rcases all m hm hi with rfl | rfl
  · exact h404
  · exact h424

private theorem no5 (r : SignRules w G)
    (h185 : 0 < w 18 → 0 < G 18 5)
    (h225 : 0 < w 22 → 0 < G 22 5) :
    ∀ m ∈ signMasks, m.testBit 5 = false → ¬ 0 < w m := by
  apply r.stop 5
  intro m hm hi
  have all : ∀ t ∈ signMasks, t.testBit 5 = false → t = 18 ∨ t = 22 := by decide +kernel
  rcases all m hm hi with rfl | rfl
  · exact h185
  · exact h225

/-- Each needed clause follows from the original gain, comparison, loss or
algebraic rule. The finite side checks cover every possible witness. -/
theorem SignRules.toClauses (r : SignRules w G) (f : Facts w G) :
    SignClauses (fun m => 0 < w m) (fun m i => 0 < w m → 0 < G m i) where
  occupied := by
    intro n18 n22 n40 n42 n49 n50 n52 n56
    obtain ⟨m, member, hm⟩ := r.occupied
    have all : ∀ t ∈ signMasks, t = 18 ∨ t = 22 ∨ t = 40 ∨ t = 42 ∨ t = 49 ∨ t = 50 ∨ t = 52 ∨ t = 56 := by decide +kernel
    rcases all m member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n18 hm
    · exact n22 hm
    · exact n40 hm
    · exact n42 hm
    · exact n49 hm
    · exact n50 hm
    · exact n52 hm
    · exact n56 hm
  v180 := fun n18 n180 => n180 (fun hw => False.elim (n18 hw))
  v182 := fun n18 n182 => n182 (fun hw => False.elim (n18 hw))
  v183 := fun n18 n183 => n183 (fun hw => False.elim (n18 hw))
  v185 := fun n18 n185 => n185 (fun hw => False.elim (n18 hw))
  v220 := fun n22 n220 => n220 (fun hw => False.elim (n22 hw))
  v223 := fun n22 n223 => n223 (fun hw => False.elim (n22 hw))
  v400 := fun n40 n400 => n400 (fun hw => False.elim (n40 hw))
  v401 := fun n40 n401 => n401 (fun hw => False.elim (n40 hw))
  v402 := fun n40 n402 => n402 (fun hw => False.elim (n40 hw))
  v404 := fun n40 n404 => n404 (fun hw => False.elim (n40 hw))
  v420 := fun n42 n420 => n420 (fun hw => False.elim (n42 hw))
  v422 := fun n42 n422 => n422 (fun hw => False.elim (n42 hw))
  v424 := fun n42 n424 => n424 (fun hw => False.elim (n42 hw))
  v491 := fun n49 n491 => n491 (fun hw => False.elim (n49 hw))
  v492 := fun n49 n492 => n492 (fun hw => False.elim (n49 hw))
  v493 := fun n49 n493 => n493 (fun hw => False.elim (n49 hw))
  v500 := fun n50 n500 => n500 (fun hw => False.elim (n50 hw))
  v502 := fun n50 n502 => n502 (fun hw => False.elim (n50 hw))
  v503 := fun n50 n503 => n503 (fun hw => False.elim (n50 hw))
  v520 := fun n52 n520 => n520 (fun hw => False.elim (n52 hw))
  v521 := fun n52 n521 => n521 (fun hw => False.elim (n52 hw))
  v523 := fun n52 n523 => n523 (fun hw => False.elim (n52 hw))
  v560 := fun n56 n560 => n560 (fun hw => False.elim (n56 hw))
  v561 := fun n56 n561 => n561 (fun hw => False.elim (n56 hw))
  v562 := fun n56 n562 => n562 (fun hw => False.elim (n56 hw))
  l180 := fun h180 h220 h400 h420 h500 h520 h560 => no0 r h180 h220 h400 h420 h500 h520 h560 18 (by decide +kernel) rfl
  l400 := fun h180 h220 h400 h420 h500 h520 h560 => no0 r h180 h220 h400 h420 h500 h520 h560 40 (by decide +kernel) rfl
  l420 := fun h180 h220 h400 h420 h500 h520 h560 => no0 r h180 h220 h400 h420 h500 h520 h560 42 (by decide +kernel) rfl
  l500 := fun h180 h220 h400 h420 h500 h520 h560 => no0 r h180 h220 h400 h420 h500 h520 h560 50 (by decide +kernel) rfl
  l520 := fun h180 h220 h400 h420 h500 h520 h560 => no0 r h180 h220 h400 h420 h500 h520 h560 52 (by decide +kernel) rfl
  l560 := fun h180 h220 h400 h420 h500 h520 h560 => no0 r h180 h220 h400 h420 h500 h520 h560 56 (by decide +kernel) rfl
  l401 := fun h401 h491 h521 h561 => no1 r h401 h491 h521 h561 40 (by decide +kernel) rfl
  l491 := fun h401 h491 h521 h561 => no1 r h401 h491 h521 h561 49 (by decide +kernel) rfl
  l521 := fun h401 h491 h521 h561 => no1 r h401 h491 h521 h561 52 (by decide +kernel) rfl
  l561 := fun h401 h491 h521 h561 => no1 r h401 h491 h521 h561 56 (by decide +kernel) rfl
  l182 := fun h182 h402 h422 h492 h502 h562 => no2 r h182 h402 h422 h492 h502 h562 18 (by decide +kernel) rfl
  l402 := fun h182 h402 h422 h492 h502 h562 => no2 r h182 h402 h422 h492 h502 h562 40 (by decide +kernel) rfl
  l422 := fun h182 h402 h422 h492 h502 h562 => no2 r h182 h402 h422 h492 h502 h562 42 (by decide +kernel) rfl
  l492 := fun h182 h402 h422 h492 h502 h562 => no2 r h182 h402 h422 h492 h502 h562 49 (by decide +kernel) rfl
  l502 := fun h182 h402 h422 h492 h502 h562 => no2 r h182 h402 h422 h492 h502 h562 50 (by decide +kernel) rfl
  l562 := fun h182 h402 h422 h492 h502 h562 => no2 r h182 h402 h422 h492 h502 h562 56 (by decide +kernel) rfl
  l183 := fun h183 h223 h493 h503 h523 => no3 r h183 h223 h493 h503 h523 18 (by decide +kernel) rfl
  l493 := fun h183 h223 h493 h503 h523 => no3 r h183 h223 h493 h503 h523 49 (by decide +kernel) rfl
  l503 := fun h183 h223 h493 h503 h523 => no3 r h183 h223 h493 h503 h523 50 (by decide +kernel) rfl
  l523 := fun h183 h223 h493 h503 h523 => no3 r h183 h223 h493 h503 h523 52 (by decide +kernel) rfl
  l404 := fun h404 h424 => no4 r h404 h424 40 (by decide +kernel) rfl
  l424 := fun h404 h424 => no4 r h404 h424 42 (by decide +kernel) rfl
  l185 := fun h185 h225 => no5 r h185 h225 18 (by decide +kernel) rfl
  l225 := fun h185 h225 => no5 r h185 h225 22 (by decide +kernel) rfl
  c40 := by
    intro h40 n400 n401 n402 n404
    obtain ⟨i, hi, hg⟩ := r.gain 40 (by decide +kernel) h40
    have valid : ∀ j : Fin 6, (40 : ℕ).testBit j.val = false → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl | rfl
    · exact n400 (fun _ => hg)
    · exact n401 (fun _ => hg)
    · exact n402 (fun _ => hg)
    · exact n404 (fun _ => hg)
  c42 := by
    intro h42 n420 n422 n424
    obtain ⟨i, hi, hg⟩ := r.gain 42 (by decide +kernel) h42
    have valid : ∀ j : Fin 6, (42 : ℕ).testBit j.val = false → j = 0 ∨ j = 2 ∨ j = 4 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl
    · exact n420 (fun _ => hg)
    · exact n422 (fun _ => hg)
    · exact n424 (fun _ => hg)
  c49 := by
    intro h49 n491 n492 n493
    obtain ⟨i, hi, hg⟩ := r.gain 49 (by decide +kernel) h49
    have valid : ∀ j : Fin 6, (49 : ℕ).testBit j.val = false → j = 1 ∨ j = 2 ∨ j = 3 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl
    · exact n491 (fun _ => hg)
    · exact n492 (fun _ => hg)
    · exact n493 (fun _ => hg)
  c50 := by
    intro h50 n500 n502 n503
    obtain ⟨i, hi, hg⟩ := r.gain 50 (by decide +kernel) h50
    have valid : ∀ j : Fin 6, (50 : ℕ).testBit j.val = false → j = 0 ∨ j = 2 ∨ j = 3 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl
    · exact n500 (fun _ => hg)
    · exact n502 (fun _ => hg)
    · exact n503 (fun _ => hg)
  c56 := by
    intro h56 n560 n561 n562
    obtain ⟨i, hi, hg⟩ := r.gain 56 (by decide +kernel) h56
    have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl
    · exact n560 (fun _ => hg)
    · exact n561 (fun _ => hg)
    · exact n562 (fun _ => hg)
  p1840 := by
    intro h18 h40 n183 n185 n401 n404
    rcases r.pair 18 (by decide +kernel) 40 (by decide +kernel)
        (by decide +kernel) h18 h40 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (18 : ℕ).testBit j.val = false → (40 : ℕ).testBit j.val = true → j = 3 ∨ j = 5 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n183 (fun _ => hg)
      · exact n185 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (40 : ℕ).testBit j.val = false → (18 : ℕ).testBit j.val = true → j = 1 ∨ j = 4 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n401 (fun _ => hg)
      · exact n404 (fun _ => hg)
  p1842 := by
    intro h18 h42 n183 n185 n424
    rcases r.pair 18 (by decide +kernel) 42 (by decide +kernel)
        (by decide +kernel) h18 h42 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (18 : ℕ).testBit j.val = false → (42 : ℕ).testBit j.val = true → j = 3 ∨ j = 5 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n183 (fun _ => hg)
      · exact n185 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (42 : ℕ).testBit j.val = false → (18 : ℕ).testBit j.val = true → j = 4 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n424 (fun _ => hg)
  p1850 := by
    intro h18 h50 n185
    rcases r.pair 18 (by decide +kernel) 50 (by decide +kernel)
        (by decide +kernel) h18 h50 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (18 : ℕ).testBit j.val = false → (50 : ℕ).testBit j.val = true → j = 5 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n185 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (50 : ℕ).testBit j.val = false → (18 : ℕ).testBit j.val = true → False := by decide +kernel
      exact valid i hi hj
  p1856 := by
    intro h18 h56 n183 n185 n561
    rcases r.pair 18 (by decide +kernel) 56 (by decide +kernel)
        (by decide +kernel) h18 h56 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (18 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → j = 3 ∨ j = 5 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n183 (fun _ => hg)
      · exact n185 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (18 : ℕ).testBit j.val = true → j = 1 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n561 (fun _ => hg)
  p4042 := by
    intro h40 h42 n401
    rcases r.pair 40 (by decide +kernel) 42 (by decide +kernel)
        (by decide +kernel) h40 h42 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (40 : ℕ).testBit j.val = false → (42 : ℕ).testBit j.val = true → j = 1 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n401 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (42 : ℕ).testBit j.val = false → (40 : ℕ).testBit j.val = true → False := by decide +kernel
      exact valid i hi hj
  p4049 := by
    intro h40 h49 n400 n404 n493
    rcases r.pair 40 (by decide +kernel) 49 (by decide +kernel)
        (by decide +kernel) h40 h49 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (40 : ℕ).testBit j.val = false → (49 : ℕ).testBit j.val = true → j = 0 ∨ j = 4 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n400 (fun _ => hg)
      · exact n404 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (49 : ℕ).testBit j.val = false → (40 : ℕ).testBit j.val = true → j = 3 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n493 (fun _ => hg)
  p4050 := by
    intro h40 h50 n401 n404 n503
    rcases r.pair 40 (by decide +kernel) 50 (by decide +kernel)
        (by decide +kernel) h40 h50 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (40 : ℕ).testBit j.val = false → (50 : ℕ).testBit j.val = true → j = 1 ∨ j = 4 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n401 (fun _ => hg)
      · exact n404 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (50 : ℕ).testBit j.val = false → (40 : ℕ).testBit j.val = true → j = 3 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n503 (fun _ => hg)
  p4056 := by
    intro h40 h56 n404
    rcases r.pair 40 (by decide +kernel) 56 (by decide +kernel)
        (by decide +kernel) h40 h56 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (40 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → j = 4 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n404 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (40 : ℕ).testBit j.val = true → False := by decide +kernel
      exact valid i hi hj
  p4250 := by
    intro h42 h50 n424 n503
    rcases r.pair 42 (by decide +kernel) 50 (by decide +kernel)
        (by decide +kernel) h42 h50 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (42 : ℕ).testBit j.val = false → (50 : ℕ).testBit j.val = true → j = 4 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n424 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (50 : ℕ).testBit j.val = false → (42 : ℕ).testBit j.val = true → j = 3 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n503 (fun _ => hg)
  p4256 := by
    intro h42 h56 n424 n561
    rcases r.pair 42 (by decide +kernel) 56 (by decide +kernel)
        (by decide +kernel) h42 h56 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (42 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → j = 4 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n424 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (42 : ℕ).testBit j.val = true → j = 1 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n561 (fun _ => hg)
  p4952 := by
    intro h49 h52 n492 n520
    rcases r.pair 49 (by decide +kernel) 52 (by decide +kernel)
        (by decide +kernel) h49 h52 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (49 : ℕ).testBit j.val = false → (52 : ℕ).testBit j.val = true → j = 2 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n492 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (52 : ℕ).testBit j.val = false → (49 : ℕ).testBit j.val = true → j = 0 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n520 (fun _ => hg)
  p4956 := by
    intro h49 h56 n493 n560
    rcases r.pair 49 (by decide +kernel) 56 (by decide +kernel)
        (by decide +kernel) h49 h56 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (49 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → j = 3 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n493 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (49 : ℕ).testBit j.val = true → j = 0 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n560 (fun _ => hg)
  p5052 := by
    intro h50 h52 n502 n521
    rcases r.pair 50 (by decide +kernel) 52 (by decide +kernel)
        (by decide +kernel) h50 h52 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (50 : ℕ).testBit j.val = false → (52 : ℕ).testBit j.val = true → j = 2 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n502 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (52 : ℕ).testBit j.val = false → (50 : ℕ).testBit j.val = true → j = 1 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n521 (fun _ => hg)
  p5056 := by
    intro h50 h56 n503 n561
    rcases r.pair 50 (by decide +kernel) 56 (by decide +kernel)
        (by decide +kernel) h50 h56 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (50 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → j = 3 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n503 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (50 : ℕ).testBit j.val = true → j = 1 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n561 (fun _ => hg)
  a1 := fun no => no f.a1
  a2 := fun no => no f.a2
  a3 := fun no => no f.a3
  i1a := by
    intro h18 h22 h183 n223
    apply n223
    intro _
    rw [← f.id1 h18 h22]
    exact h183 h18
  i2a := by
    intro h40 h42 h400 n420
    apply n420
    intro _
    rw [← f.id2 h40 h42]
    exact h400 h40
  i3a := by
    intro h40 h42 h402 n422
    apply n422
    intro _
    rw [← f.id3 h40 h42]
    exact h402 h40
  f1 := by
    intro h18 h49 n180 n185
    rcases f.f1 h18 h49 with hg | hg
    · exact n180 (fun _ => hg)
    · exact n185 (fun _ => hg)
  f2 := by
    intro h18 h49 n185 n491
    rcases f.f2 h18 h49 with hg | hg
    · exact n185 (fun _ => hg)
    · exact n491 (fun _ => hg)
  f3 := by
    intro h18 h22 h49 n185 n220
    rcases f.f3 h18 h22 h49 with hg | hg
    · exact n185 (fun _ => hg)
    · exact n220 (fun _ => hg)
  f4 := by
    intro h40 h52 n402 n404
    rcases f.f4 h40 h52 with hg | hg
    · exact n402 (fun _ => hg)
    · exact n404 (fun _ => hg)
  f5 := by
    intro h42 h49 n424 n493
    rcases f.f5 h42 h49 with hg | hg
    · exact n424 (fun _ => hg)
    · exact n493 (fun _ => hg)
  f6 := fun h49 h50 n491 => n491 (fun _ => f.f6 h49 h50)
  f7 := fun h49 h50 n500 => n500 (fun _ => f.f7 h49 h50)
  f8 := fun h52 h56 n562 => n562 (fun _ => f.f8 h52 h56)

/-- The nine possible occupied-mask sets, expressed by two independent
three-way choices and two compulsory masks. No realizability is asserted. -/
theorem nine_supports (r : SignRules w G) (f : Facts w G) :
    SupportShape (fun m => 0 < w m) :=
  (r.toClauses f).shape

/-- The signs needed to restrict the weighted mean to masks 18, 22, 49, 50.
Mask 49 is necessarily occupied. The seven gains are conditional on mass. -/
theorem signs (r : SignRules w G) (f : Facts w G) :
    0 < w 49 ∧
    (0 < w 18 → 0 < G 18 0) ∧
    (0 < w 22 → 0 < G 22 0) ∧
    (0 < w 49 → 0 < G 49 1) ∧
    (0 < w 50 → 0 < G 50 0) ∧
    (0 < w 40 → 0 < G 40 2) ∧
    (0 < w 42 → 0 < G 42 2) ∧
    (0 < w 56 → 0 < G 56 2) :=
  (r.toClauses f).conclusion

open Lean Elab Command in
run_cmd do
  for decl in #[``SignRules.stop, ``SignRules.toClauses, ``nine_supports, ``signs] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1702
