import Maths.SixSpeciesClassification.Hybrid.Opt1745Facts
import Maths.SixSpeciesClassification.Hybrid.Opt1745SignCore

/-! Apply the purely propositional proof to growth rates and weights.
P is a gain conditional on occupancy. L requires both occupancy and a loss.
The two propositions need not exhaust the possibilities at an occupied face. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

variable {w : ℕ → ℝ} {G : ℕ → Fin 6 → ℝ}

/-- Each needed clause follows from a gain, comparison, loss or algebraic
rule. The finite side checks cover every possible witness. -/
theorem SignRules.toClauses (r : SignRules w G) (f : Facts w G) :
    SignClauses (fun m => 0 < w m) (fun m i => 0 < w m → 0 < G m i)
      (fun m i => 0 < w m ∧ G m i < 0) where
  occupied := by
    intro n22 n23 n28 n29 n35 n38 n56 n58
    obtain ⟨m, member, hm⟩ := r.occupied
    have all : ∀ t ∈ signMasks, t = 22 ∨ t = 23 ∨ t = 28 ∨ t = 29 ∨ t = 35 ∨ t = 38 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all m member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n22 hm
    · exact n23 hm
    · exact n28 hm
    · exact n29 hm
    · exact n35 hm
    · exact n38 hm
    · exact n56 hm
    · exact n58 hm
  o220 := fun hl no => no hl.1
  x220 := fun hl hp => (hp hl.1).not_gt hl.2
  l220 := by
    intro h22 h220 n1280 n1380 n1560 n1580
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 22 (by decide +kernel) 0 rfl h22 (h220 h22)
    have all : ∀ t ∈ signMasks, t.testBit 0 = false → t = 22 ∨ t = 28 ∨ t = 38 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl | rfl
    · exact (h220 h22).not_gt neg
    · exact n1280 ⟨wn,neg⟩
    · exact n1380 ⟨wn,neg⟩
    · exact n1560 ⟨wn,neg⟩
    · exact n1580 ⟨wn,neg⟩
  o223 := fun hl no => no hl.1
  l223 := by
    intro h22 h223 n1233 n1353 n1383
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 22 (by decide +kernel) 3 rfl h22 (h223 h22)
    have all : ∀ t ∈ signMasks, t.testBit 3 = false → t = 22 ∨ t = 23 ∨ t = 35 ∨ t = 38 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact (h223 h22).not_gt neg
    · exact n1233 ⟨wn,neg⟩
    · exact n1353 ⟨wn,neg⟩
    · exact n1383 ⟨wn,neg⟩
  o225 := fun hl no => no hl.1
  x225 := fun hl hp => (hp hl.1).not_gt hl.2
  l225 := by
    intro h22 h225 n1235 n1285 n1295
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 22 (by decide +kernel) 5 rfl h22 (h225 h22)
    have all : ∀ t ∈ signMasks, t.testBit 5 = false → t = 22 ∨ t = 23 ∨ t = 28 ∨ t = 29 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact (h225 h22).not_gt neg
    · exact n1235 ⟨wn,neg⟩
    · exact n1285 ⟨wn,neg⟩
    · exact n1295 ⟨wn,neg⟩
  x233 := fun hl hp => (hp hl.1).not_gt hl.2
  l233 := by
    intro h23 h233 n1223 n1353 n1383
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 23 (by decide +kernel) 3 rfl h23 (h233 h23)
    have all : ∀ t ∈ signMasks, t.testBit 3 = false → t = 22 ∨ t = 23 ∨ t = 35 ∨ t = 38 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact n1223 ⟨wn,neg⟩
    · exact (h233 h23).not_gt neg
    · exact n1353 ⟨wn,neg⟩
    · exact n1383 ⟨wn,neg⟩
  v235 := fun n23 n235 => n235 (fun hw => False.elim (n23 hw))
  o235 := fun hl no => no hl.1
  x235 := fun hl hp => (hp hl.1).not_gt hl.2
  l235 := by
    intro h23 h235 n1225 n1285 n1295
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 23 (by decide +kernel) 5 rfl h23 (h235 h23)
    have all : ∀ t ∈ signMasks, t.testBit 5 = false → t = 22 ∨ t = 23 ∨ t = 28 ∨ t = 29 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact n1225 ⟨wn,neg⟩
    · exact (h235 h23).not_gt neg
    · exact n1285 ⟨wn,neg⟩
    · exact n1295 ⟨wn,neg⟩
  o280 := fun hl no => no hl.1
  x280 := fun hl hp => (hp hl.1).not_gt hl.2
  l280 := by
    intro h28 h280 n1220 n1380 n1560 n1580
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 28 (by decide +kernel) 0 rfl h28 (h280 h28)
    have all : ∀ t ∈ signMasks, t.testBit 0 = false → t = 22 ∨ t = 28 ∨ t = 38 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl | rfl
    · exact n1220 ⟨wn,neg⟩
    · exact (h280 h28).not_gt neg
    · exact n1380 ⟨wn,neg⟩
    · exact n1560 ⟨wn,neg⟩
    · exact n1580 ⟨wn,neg⟩
  o281 := fun hl no => no hl.1
  o285 := fun hl no => no hl.1
  x285 := fun hl hp => (hp hl.1).not_gt hl.2
  l285 := by
    intro h28 h285 n1225 n1235 n1295
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 28 (by decide +kernel) 5 rfl h28 (h285 h28)
    have all : ∀ t ∈ signMasks, t.testBit 5 = false → t = 22 ∨ t = 23 ∨ t = 28 ∨ t = 29 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact n1225 ⟨wn,neg⟩
    · exact n1235 ⟨wn,neg⟩
    · exact (h285 h28).not_gt neg
    · exact n1295 ⟨wn,neg⟩
  o291 := fun hl no => no hl.1
  x291 := fun hl hp => (hp hl.1).not_gt hl.2
  x295 := fun hl hp => (hp hl.1).not_gt hl.2
  l295 := by
    intro h29 h295 n1225 n1235 n1285
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 29 (by decide +kernel) 5 rfl h29 (h295 h29)
    have all : ∀ t ∈ signMasks, t.testBit 5 = false → t = 22 ∨ t = 23 ∨ t = 28 ∨ t = 29 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact n1225 ⟨wn,neg⟩
    · exact n1235 ⟨wn,neg⟩
    · exact n1285 ⟨wn,neg⟩
    · exact (h295 h29).not_gt neg
  o352 := fun hl no => no hl.1
  x352 := fun hl hp => (hp hl.1).not_gt hl.2
  l352 := by
    intro h35 h352 n1562 n1582
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 35 (by decide +kernel) 2 rfl h35 (h352 h35)
    have all : ∀ t ∈ signMasks, t.testBit 2 = false → t = 35 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl
    · exact (h352 h35).not_gt neg
    · exact n1562 ⟨wn,neg⟩
    · exact n1582 ⟨wn,neg⟩
  o353 := fun hl no => no hl.1
  x353 := fun hl hp => (hp hl.1).not_gt hl.2
  l353 := by
    intro h35 h353 n1223 n1233 n1383
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 35 (by decide +kernel) 3 rfl h35 (h353 h35)
    have all : ∀ t ∈ signMasks, t.testBit 3 = false → t = 22 ∨ t = 23 ∨ t = 35 ∨ t = 38 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact n1223 ⟨wn,neg⟩
    · exact n1233 ⟨wn,neg⟩
    · exact (h353 h35).not_gt neg
    · exact n1383 ⟨wn,neg⟩
  o354 := fun hl no => no hl.1
  x354 := fun hl hp => (hp hl.1).not_gt hl.2
  l354 := by
    intro h35 h354 n1384
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 35 (by decide +kernel) 4 rfl h35 (h354 h35)
    have all : ∀ t ∈ signMasks, t.testBit 4 = false → t = 35 ∨ t = 38 := by decide +kernel
    rcases all n hn hj with rfl | rfl
    · exact (h354 h35).not_gt neg
    · exact n1384 ⟨wn,neg⟩
  o380 := fun hl no => no hl.1
  x380 := fun hl hp => (hp hl.1).not_gt hl.2
  l380 := by
    intro h38 h380 n1220 n1280 n1560 n1580
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 38 (by decide +kernel) 0 rfl h38 (h380 h38)
    have all : ∀ t ∈ signMasks, t.testBit 0 = false → t = 22 ∨ t = 28 ∨ t = 38 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl | rfl
    · exact n1220 ⟨wn,neg⟩
    · exact n1280 ⟨wn,neg⟩
    · exact (h380 h38).not_gt neg
    · exact n1560 ⟨wn,neg⟩
    · exact n1580 ⟨wn,neg⟩
  o383 := fun hl no => no hl.1
  l383 := by
    intro h38 h383 n1223 n1233 n1353
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 38 (by decide +kernel) 3 rfl h38 (h383 h38)
    have all : ∀ t ∈ signMasks, t.testBit 3 = false → t = 22 ∨ t = 23 ∨ t = 35 ∨ t = 38 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl
    · exact n1223 ⟨wn,neg⟩
    · exact n1233 ⟨wn,neg⟩
    · exact n1353 ⟨wn,neg⟩
    · exact (h383 h38).not_gt neg
  o384 := fun hl no => no hl.1
  x384 := fun hl hp => (hp hl.1).not_gt hl.2
  l384 := by
    intro h38 h384 n1354
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 38 (by decide +kernel) 4 rfl h38 (h384 h38)
    have all : ∀ t ∈ signMasks, t.testBit 4 = false → t = 35 ∨ t = 38 := by decide +kernel
    rcases all n hn hj with rfl | rfl
    · exact n1354 ⟨wn,neg⟩
    · exact (h384 h38).not_gt neg
  o560 := fun hl no => no hl.1
  x560 := fun hl hp => (hp hl.1).not_gt hl.2
  l560 := by
    intro h56 h560 n1220 n1280 n1380 n1580
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 56 (by decide +kernel) 0 rfl h56 (h560 h56)
    have all : ∀ t ∈ signMasks, t.testBit 0 = false → t = 22 ∨ t = 28 ∨ t = 38 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl | rfl
    · exact n1220 ⟨wn,neg⟩
    · exact n1280 ⟨wn,neg⟩
    · exact n1380 ⟨wn,neg⟩
    · exact (h560 h56).not_gt neg
    · exact n1580 ⟨wn,neg⟩
  x561 := fun hl hp => (hp hl.1).not_gt hl.2
  l561 := by
    intro h56 h561 n1281 n1291
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 56 (by decide +kernel) 1 rfl h56 (h561 h56)
    have all : ∀ t ∈ signMasks, t.testBit 1 = false → t = 28 ∨ t = 29 ∨ t = 56 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl
    · exact n1281 ⟨wn,neg⟩
    · exact n1291 ⟨wn,neg⟩
    · exact (h561 h56).not_gt neg
  o562 := fun hl no => no hl.1
  x562 := fun hl hp => (hp hl.1).not_gt hl.2
  l562 := by
    intro h56 h562 n1352 n1582
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 56 (by decide +kernel) 2 rfl h56 (h562 h56)
    have all : ∀ t ∈ signMasks, t.testBit 2 = false → t = 35 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl
    · exact n1352 ⟨wn,neg⟩
    · exact (h562 h56).not_gt neg
    · exact n1582 ⟨wn,neg⟩
  x580 := fun hl hp => (hp hl.1).not_gt hl.2
  l580 := by
    intro h58 h580 n1220 n1280 n1380 n1560
    obtain ⟨n,hn,hj,wn,neg⟩ := r.loss 58 (by decide +kernel) 0 rfl h58 (h580 h58)
    have all : ∀ t ∈ signMasks, t.testBit 0 = false → t = 22 ∨ t = 28 ∨ t = 38 ∨ t = 56 ∨ t = 58 := by decide +kernel
    rcases all n hn hj with rfl | rfl | rfl | rfl | rfl
    · exact n1220 ⟨wn,neg⟩
    · exact n1280 ⟨wn,neg⟩
    · exact n1380 ⟨wn,neg⟩
    · exact n1560 ⟨wn,neg⟩
    · exact (h580 h58).not_gt neg
  v582 := fun n58 n582 => n582 (fun hw => False.elim (n58 hw))
  o582 := fun hl no => no hl.1
  x582 := fun hl hp => (hp hl.1).not_gt hl.2
  c38 := by
    intro h38 n380 n383 n384
    obtain ⟨i, hi, hg⟩ := r.gain 38 (by decide +kernel) h38
    have valid : ∀ j : Fin 6, (38 : ℕ).testBit j.val = false → j = 0 ∨ j = 3 ∨ j = 4 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl
    · exact n380 (fun _ => hg)
    · exact n383 (fun _ => hg)
    · exact n384 (fun _ => hg)
  c56 := by
    intro h56 n560 n561 n562
    obtain ⟨i, hi, hg⟩ := r.gain 56 (by decide +kernel) h56
    have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases valid i hi with rfl | rfl | rfl
    · exact n560 (fun _ => hg)
    · exact n561 (fun _ => hg)
    · exact n562 (fun _ => hg)
  p2238 := by
    intro h22 h38 n225 n384
    rcases r.pair 22 (by decide +kernel) 38 (by decide +kernel)
        (by decide +kernel) h22 h38 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (22 : ℕ).testBit j.val = false → (38 : ℕ).testBit j.val = true → j = 5 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n225 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (38 : ℕ).testBit j.val = false → (22 : ℕ).testBit j.val = true → j = 4 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n384 (fun _ => hg)
  p3556 := by
    intro h35 h56 n353 n354 n560 n561
    rcases r.pair 35 (by decide +kernel) 56 (by decide +kernel)
        (by decide +kernel) h35 h56 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (35 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → j = 3 ∨ j = 4 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n353 (fun _ => hg)
      · exact n354 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (35 : ℕ).testBit j.val = true → j = 0 ∨ j = 1 := by decide +kernel
      rcases valid i hi hj with rfl | rfl
      · exact n560 (fun _ => hg)
      · exact n561 (fun _ => hg)
  p5658 := by
    intro h56 h58 n561
    rcases r.pair 56 (by decide +kernel) 58 (by decide +kernel)
        (by decide +kernel) h56 h58 with ⟨i,hi,hj,hg⟩ | ⟨i,hi,hj,hg⟩
    · have valid : ∀ j : Fin 6, (56 : ℕ).testBit j.val = false → (58 : ℕ).testBit j.val = true → j = 1 := by decide +kernel
      rcases valid i hi hj with rfl
      exact n561 (fun _ => hg)
    · have valid : ∀ j : Fin 6, (58 : ℕ).testBit j.val = false → (56 : ℕ).testBit j.val = true → False := by decide +kernel
      exact valid i hi hj
  a1 := fun no => no f.a1
  a2 := fun no => no f.a2
  a3 := fun no => no f.a3
  a4 := fun no => no f.a4
  a5 := fun no => no f.a5
  a6 := fun no => no f.a6
  f1 := by
    intro h22 h29 n223 n291
    rcases f.f1 h22 h29 with hg | hg
    · exact n223 (fun _ => hg)
    · exact n291 (fun _ => hg)
  f2 := fun h23 h35 n235 => n235 (fun _ => f.f2 h23 h35)
  f3 := fun h28 h56 n285 => n285 (fun _ => f.f3 h28 h56)
  f4 := by
    intro h38 n380 n384
    rcases f.f4 h38 with hg | hg
    · exact n380 (fun _ => hg)
    · exact n384 (fun _ => hg)
  f5 := by
    intro h38 h56 n380 n1560 n562
    rcases f.f5 h38 h56 with hg | hg | hg
    · exact n380 (fun _ => hg)
    · exact n1560 ⟨h56,hg⟩
    · exact n562 (fun _ => hg)
  f6 := by
    intro h35 h38 h58 n354 n380 n582
    rcases f.f6 h35 h38 h58 with hg | hg | hg
    · exact n354 (fun _ => hg)
    · exact n380 (fun _ => hg)
    · exact n582 (fun _ => hg)
  f7 := by
    intro h23 h29 h38 n235 n291 n384
    rcases f.f7 h23 h29 h38 with hg | hg | hg
    · exact n235 (fun _ => hg)
    · exact n291 (fun _ => hg)
    · exact n384 (fun _ => hg)
  r := by
    intro h28 h56 n1380 n1291
    rcases f.r h28 h56 (f.f3 h28 h56).le with hg | hg
    · exact n1380 hg
    · exact n1291 hg
  t := by
    intro h22 h35 h56 n1380 n1235 n1285 n1561
    rcases f.t h22 h35 h56 with hg | hg | hg | hg
    · exact n1380 hg
    · exact n1235 hg
    · exact n1285 hg
    · exact n1561 ⟨h56,hg⟩

/-- The required support, strict losses and conditional gains for point 1745.
This implication allows zero rates and needs no equal-rate assumptions. -/
theorem signs (rules : SignRules w G) (f : Facts w G) :
    0 < w 22 ∧ 0 < w 35 ∧ 0 < w 38 ∧ 0 < w 56 ∧ (0 < w 28 ∨ 0 < w 29) ∧
    G 22 5 < 0 ∧ G 35 4 < 0 ∧ G 38 0 < 0 ∧ G 56 0 < 0 ∧ G 56 2 < 0 ∧
    (0 < w 23 → 0 < G 23 5) ∧ (0 < w 58 → 0 < G 58 0) ∧ (0 < w 58 → 0 < G 58 2) := by
  obtain ⟨a,b,c,d,e,j,k,l,m,n,p,q,s⟩ := (rules.toClauses f).conclusion
  exact ⟨a,b,c,d,e,j.2,k.2,l.2,m.2,n.2,p,q,s⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``SignRules.toClauses, ``signs] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745
