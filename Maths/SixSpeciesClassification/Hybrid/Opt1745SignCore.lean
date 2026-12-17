import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Propositional deduction for point 1745. O denotes occupancy, P denotes a
gain conditional on occupancy, and L denotes occupancy with a strict loss.
Each clause rules out simultaneous falsity of all of its literals. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The clauses used in the deduction. See SignRules.toClauses for their proofs. -/
structure SignClauses (O : Nat → Prop) (P L : Nat → Fin 6 → Prop) : Prop where
  occupied : (¬ O 22) → (¬ O 23) → (¬ O 28) → (¬ O 29) → (¬ O 35) → (¬ O 38) → (¬ O 56) → (¬ O 58) → False
  o220 : L 22 0 → (¬ O 22) → False
  x220 : L 22 0 → P 22 0 → False
  l220 : O 22 → P 22 0 → (¬ L 28 0) → (¬ L 38 0) → (¬ L 56 0) → (¬ L 58 0) → False
  o223 : L 22 3 → (¬ O 22) → False
  l223 : O 22 → P 22 3 → (¬ L 23 3) → (¬ L 35 3) → (¬ L 38 3) → False
  o225 : L 22 5 → (¬ O 22) → False
  x225 : L 22 5 → P 22 5 → False
  l225 : O 22 → P 22 5 → (¬ L 23 5) → (¬ L 28 5) → (¬ L 29 5) → False
  x233 : L 23 3 → P 23 3 → False
  l233 : O 23 → P 23 3 → (¬ L 22 3) → (¬ L 35 3) → (¬ L 38 3) → False
  v235 : (¬ O 23) → (¬ P 23 5) → False
  o235 : L 23 5 → (¬ O 23) → False
  x235 : L 23 5 → P 23 5 → False
  l235 : O 23 → P 23 5 → (¬ L 22 5) → (¬ L 28 5) → (¬ L 29 5) → False
  o280 : L 28 0 → (¬ O 28) → False
  x280 : L 28 0 → P 28 0 → False
  l280 : O 28 → P 28 0 → (¬ L 22 0) → (¬ L 38 0) → (¬ L 56 0) → (¬ L 58 0) → False
  o281 : L 28 1 → (¬ O 28) → False
  o285 : L 28 5 → (¬ O 28) → False
  x285 : L 28 5 → P 28 5 → False
  l285 : O 28 → P 28 5 → (¬ L 22 5) → (¬ L 23 5) → (¬ L 29 5) → False
  o291 : L 29 1 → (¬ O 29) → False
  x291 : L 29 1 → P 29 1 → False
  x295 : L 29 5 → P 29 5 → False
  l295 : O 29 → P 29 5 → (¬ L 22 5) → (¬ L 23 5) → (¬ L 28 5) → False
  o352 : L 35 2 → (¬ O 35) → False
  x352 : L 35 2 → P 35 2 → False
  l352 : O 35 → P 35 2 → (¬ L 56 2) → (¬ L 58 2) → False
  o353 : L 35 3 → (¬ O 35) → False
  x353 : L 35 3 → P 35 3 → False
  l353 : O 35 → P 35 3 → (¬ L 22 3) → (¬ L 23 3) → (¬ L 38 3) → False
  o354 : L 35 4 → (¬ O 35) → False
  x354 : L 35 4 → P 35 4 → False
  l354 : O 35 → P 35 4 → (¬ L 38 4) → False
  o380 : L 38 0 → (¬ O 38) → False
  x380 : L 38 0 → P 38 0 → False
  l380 : O 38 → P 38 0 → (¬ L 22 0) → (¬ L 28 0) → (¬ L 56 0) → (¬ L 58 0) → False
  o383 : L 38 3 → (¬ O 38) → False
  l383 : O 38 → P 38 3 → (¬ L 22 3) → (¬ L 23 3) → (¬ L 35 3) → False
  o384 : L 38 4 → (¬ O 38) → False
  x384 : L 38 4 → P 38 4 → False
  l384 : O 38 → P 38 4 → (¬ L 35 4) → False
  o560 : L 56 0 → (¬ O 56) → False
  x560 : L 56 0 → P 56 0 → False
  l560 : O 56 → P 56 0 → (¬ L 22 0) → (¬ L 28 0) → (¬ L 38 0) → (¬ L 58 0) → False
  x561 : L 56 1 → P 56 1 → False
  l561 : O 56 → P 56 1 → (¬ L 28 1) → (¬ L 29 1) → False
  o562 : L 56 2 → (¬ O 56) → False
  x562 : L 56 2 → P 56 2 → False
  l562 : O 56 → P 56 2 → (¬ L 35 2) → (¬ L 58 2) → False
  x580 : L 58 0 → P 58 0 → False
  l580 : O 58 → P 58 0 → (¬ L 22 0) → (¬ L 28 0) → (¬ L 38 0) → (¬ L 56 0) → False
  v582 : (¬ O 58) → (¬ P 58 2) → False
  o582 : L 58 2 → (¬ O 58) → False
  x582 : L 58 2 → P 58 2 → False
  c38 : O 38 → (¬ P 38 0) → (¬ P 38 3) → (¬ P 38 4) → False
  c56 : O 56 → (¬ P 56 0) → (¬ P 56 1) → (¬ P 56 2) → False
  p2238 : O 22 → O 38 → (¬ P 22 5) → (¬ P 38 4) → False
  p3556 : O 35 → O 56 → (¬ P 35 3) → (¬ P 35 4) → (¬ P 56 0) → (¬ P 56 1) → False
  p5658 : O 56 → O 58 → (¬ P 56 1) → False
  a1 : (¬ P 22 0) → False
  a2 : (¬ P 23 3) → False
  a3 : (¬ P 28 0) → False
  a4 : (¬ P 29 5) → False
  a5 : (¬ P 35 2) → False
  a6 : (¬ P 58 0) → False
  f1 : O 22 → O 29 → (¬ P 22 3) → (¬ P 29 1) → False
  f2 : O 23 → O 35 → (¬ P 23 5) → False
  f3 : O 28 → O 56 → (¬ P 28 5) → False
  f4 : O 38 → (¬ P 38 0) → (¬ P 38 4) → False
  f5 : O 38 → O 56 → (¬ P 38 0) → (¬ L 56 0) → (¬ P 56 2) → False
  f6 : O 35 → O 38 → O 58 → (¬ P 35 4) → (¬ P 38 0) → (¬ P 58 2) → False
  f7 : O 23 → O 29 → O 38 → (¬ P 23 5) → (¬ P 29 1) → (¬ P 38 4) → False
  r : O 28 → O 56 → (¬ L 38 0) → (¬ L 29 1) → False
  t : O 22 → O 35 → O 56 → (¬ L 38 0) → (¬ L 23 5) → (¬ L 28 5) → (¬ L 56 1) → False

namespace SignClauses
variable {O : Nat → Prop} {P L : Nat → Fin 6 → Prop}

private theorem at22 (r : SignClauses O P L) : (¬ O 22) → False := by
  intro n22
  have n1220 : (¬ L 22 0) := fun z => r.o220 z n22
  have n1223 : (¬ L 22 3) := fun z => r.o223 z n22
  have n1225 : (¬ L 22 5) := fun z => r.o225 z n22
  have h233 : P 23 3 := Classical.byContradiction (fun z => r.a2 z)
  have h280 : P 28 0 := Classical.byContradiction (fun z => r.a3 z)
  have h295 : P 29 5 := Classical.byContradiction (fun z => r.a4 z)
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h580 : P 58 0 := Classical.byContradiction (fun z => r.a6 z)
  have n1233 : (¬ L 23 3) := fun z => r.x233 z h233
  have n1280 : (¬ L 28 0) := fun z => r.x280 z h280
  have n1295 : (¬ L 29 5) := fun z => r.x295 z h295
  have n1352 : (¬ L 35 2) := fun z => r.x352 z h352
  have n1580 : (¬ L 58 0) := fun z => r.x580 z h580
  by_cases h56 : O 56
  · by_cases h38 : O 38
    · by_cases h28 : O 28
      · have h285 : P 28 5 := Classical.byContradiction (fun z => r.f3 h28 h56 z)
        have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l285 h28 h285 n1225 z n1295)
        have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
        have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
        have n35 : (¬ O 35) := fun z => r.f2 h23 z n235
        have n1353 : (¬ L 35 3) := fun z => r.o353 z n35
        have n1354 : (¬ L 35 4) := fun z => r.o354 z n35
        have n383 : (¬ P 38 3) := fun z => r.l383 h38 z n1223 n1233 n1353
        have n384 : (¬ P 38 4) := fun z => r.l384 h38 z n1354
        have h380 : P 38 0 := Classical.byContradiction (fun z => r.c38 h38 z n383 n384)
        have n1380 : (¬ L 38 0) := fun z => r.x380 z h380
        have h1291 : L 29 1 := Classical.byContradiction (fun z => r.r h28 h56 n1380 z)
        have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
        have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
        exact r.f7 h23 h29 h38 n235 n291 n384
      · have n28 : (¬ O 28) := h28
        have n1281 : (¬ L 28 1) := fun z => r.o281 z n28
        have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
        by_cases h35 : O 35
        · by_cases h23 : O 23
          · have n235 : (¬ P 23 5) := fun z => r.l235 h23 z n1225 n1285 n1295
            exact r.f2 h23 h35 n235
          · have n23 : (¬ O 23) := h23
            have n1235 : (¬ L 23 5) := fun z => r.o235 z n23
            have n29 : (¬ O 29) := fun z => r.l295 z h295 n1225 n1235 n1285
            have n1291 : (¬ L 29 1) := fun z => r.o291 z n29
            have n561 : (¬ P 56 1) := fun z => r.l561 h56 z n1281 n1291
            have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
            have n1582 : (¬ L 58 2) := fun z => r.o582 z n58
            have h1562 : L 56 2 := Classical.byContradiction (fun z => r.l352 h35 h352 z n1582)
            have n562 : (¬ P 56 2) := fun z => r.x562 h1562 z
            have h560 : P 56 0 := Classical.byContradiction (fun z => r.c56 h56 z n561 n562)
            have n1560 : (¬ L 56 0) := fun z => r.x560 z h560
            have h1380 : L 38 0 := Classical.byContradiction (fun z => r.l560 h56 h560 n1220 n1280 z n1580)
            have h380 : P 38 0 := Classical.byContradiction (fun z => r.f5 h38 h56 z n1560 n562)
            exact r.x380 h1380 h380
        · have n35 : (¬ O 35) := h35
          have n1353 : (¬ L 35 3) := fun z => r.o353 z n35
          have n1354 : (¬ L 35 4) := fun z => r.o354 z n35
          have n383 : (¬ P 38 3) := fun z => r.l383 h38 z n1223 n1233 n1353
          have n384 : (¬ P 38 4) := fun z => r.l384 h38 z n1354
          have h380 : P 38 0 := Classical.byContradiction (fun z => r.c38 h38 z n383 n384)
          have h1560 : L 56 0 := Classical.byContradiction (fun z => r.l380 h38 h380 n1220 n1280 z n1580)
          have n560 : (¬ P 56 0) := fun z => r.x560 h1560 z
          by_cases h561 : P 56 1
          · have h1291 : L 29 1 := Classical.byContradiction (fun z => r.l561 h56 h561 n1281 z)
            have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
            have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
            have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l295 h29 h295 n1225 z n1285)
            have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
            have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
            exact r.f7 h23 h29 h38 n235 n291 n384
          · have n561 : (¬ P 56 1) := h561
            have h562 : P 56 2 := Classical.byContradiction (fun z => r.c56 h56 n560 n561 z)
            have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
            have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
            exact r.o582 h1582 n58
    · have n38 : (¬ O 38) := h38
      have n1380 : (¬ L 38 0) := fun z => r.o380 z n38
      have n1383 : (¬ L 38 3) := fun z => r.o383 z n38
      have n1384 : (¬ L 38 4) := fun z => r.o384 z n38
      have n560 : (¬ P 56 0) := fun z => r.l560 h56 z n1220 n1280 n1380 n1580
      by_cases h28 : O 28
      · have h285 : P 28 5 := Classical.byContradiction (fun z => r.f3 h28 h56 z)
        have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l285 h28 h285 n1225 z n1295)
        have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
        have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
        have n35 : (¬ O 35) := fun z => r.f2 h23 z n235
        have h1353 : L 35 3 := Classical.byContradiction (fun z => r.l233 h23 h233 n1223 z n1383)
        exact r.o353 h1353 n35
      · have n28 : (¬ O 28) := h28
        have n1281 : (¬ L 28 1) := fun z => r.o281 z n28
        have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
        by_cases h35 : O 35
        · have n353 : (¬ P 35 3) := fun z => r.l353 h35 z n1223 n1233 n1383
          have n354 : (¬ P 35 4) := fun z => r.l354 h35 z n1384
          have h561 : P 56 1 := Classical.byContradiction (fun z => r.p3556 h35 h56 n353 n354 n560 z)
          have h1291 : L 29 1 := Classical.byContradiction (fun z => r.l561 h56 h561 n1281 z)
          have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
          have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l295 h29 h295 n1225 z n1285)
          have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
          have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
          exact r.f2 h23 h35 n235
        · have n35 : (¬ O 35) := h35
          have n1353 : (¬ L 35 3) := fun z => r.o353 z n35
          have n23 : (¬ O 23) := fun z => r.l233 z h233 n1223 n1353 n1383
          have n1235 : (¬ L 23 5) := fun z => r.o235 z n23
          have n29 : (¬ O 29) := fun z => r.l295 z h295 n1225 n1235 n1285
          have n1291 : (¬ L 29 1) := fun z => r.o291 z n29
          have n561 : (¬ P 56 1) := fun z => r.l561 h56 z n1281 n1291
          have h562 : P 56 2 := Classical.byContradiction (fun z => r.c56 h56 n560 n561 z)
          have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
          have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
          exact r.o582 h1582 n58
  · have n56 : (¬ O 56) := h56
    have n1560 : (¬ L 56 0) := fun z => r.o560 z n56
    have n1562 : (¬ L 56 2) := fun z => r.o562 z n56
    by_cases h38 : O 38
    · have n380 : (¬ P 38 0) := fun z => r.l380 h38 z n1220 n1280 n1560 n1580
      have h384 : P 38 4 := Classical.byContradiction (fun z => r.f4 h38 n380 z)
      have h1354 : L 35 4 := Classical.byContradiction (fun z => r.l384 h38 h384 z)
      have h35 : O 35 := Classical.byContradiction (fun z => r.o354 h1354 z)
      have n354 : (¬ P 35 4) := fun z => r.x354 h1354 z
      have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l352 h35 h352 n1562 z)
      have h58 : O 58 := Classical.byContradiction (fun z => r.o582 h1582 z)
      have n582 : (¬ P 58 2) := fun z => r.x582 h1582 z
      exact r.f6 h35 h38 h58 n354 n380 n582
    · have n38 : (¬ O 38) := h38
      have n1380 : (¬ L 38 0) := fun z => r.o380 z n38
      have n1383 : (¬ L 38 3) := fun z => r.o383 z n38
      have n58 : (¬ O 58) := fun z => r.l580 z h580 n1220 n1280 n1380 n1560
      have n1582 : (¬ L 58 2) := fun z => r.o582 z n58
      have n28 : (¬ O 28) := fun z => r.l280 z h280 n1220 n1380 n1560 n1580
      have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
      have n35 : (¬ O 35) := fun z => r.l352 z h352 n1562 n1582
      have n1353 : (¬ L 35 3) := fun z => r.o353 z n35
      have n23 : (¬ O 23) := fun z => r.l233 z h233 n1223 n1353 n1383
      have n1235 : (¬ L 23 5) := fun z => r.o235 z n23
      have n29 : (¬ O 29) := fun z => r.l295 z h295 n1225 n1235 n1285
      exact r.occupied n22 n23 n28 n29 n35 n38 n56 n58

private theorem at35 (r : SignClauses O P L) : (¬ O 35) → False := by
  intro n35
  have n1352 : (¬ L 35 2) := fun z => r.o352 z n35
  have n1353 : (¬ L 35 3) := fun z => r.o353 z n35
  have n1354 : (¬ L 35 4) := fun z => r.o354 z n35
  have h220 : P 22 0 := Classical.byContradiction (fun z => r.a1 z)
  have h233 : P 23 3 := Classical.byContradiction (fun z => r.a2 z)
  have h280 : P 28 0 := Classical.byContradiction (fun z => r.a3 z)
  have h295 : P 29 5 := Classical.byContradiction (fun z => r.a4 z)
  have h580 : P 58 0 := Classical.byContradiction (fun z => r.a6 z)
  have h22 : O 22 := Classical.byContradiction (fun z => (at22 r) z)
  have n1220 : (¬ L 22 0) := fun z => r.x220 z h220
  have n1233 : (¬ L 23 3) := fun z => r.x233 z h233
  have n1280 : (¬ L 28 0) := fun z => r.x280 z h280
  have n1295 : (¬ L 29 5) := fun z => r.x295 z h295
  have n1580 : (¬ L 58 0) := fun z => r.x580 z h580
  by_cases h38 : O 38
  · have n384 : (¬ P 38 4) := fun z => r.l384 h38 z n1354
    have h225 : P 22 5 := Classical.byContradiction (fun z => r.p2238 h22 h38 z n384)
    have h380 : P 38 0 := Classical.byContradiction (fun z => r.f4 h38 z n384)
    have n1225 : (¬ L 22 5) := fun z => r.x225 z h225
    have n1380 : (¬ L 38 0) := fun z => r.x380 z h380
    have h1560 : L 56 0 := Classical.byContradiction (fun z => r.l380 h38 h380 n1220 n1280 z n1580)
    have h56 : O 56 := Classical.byContradiction (fun z => r.o560 h1560 z)
    have n560 : (¬ P 56 0) := fun z => r.x560 h1560 z
    by_cases h28 : O 28
    · have h285 : P 28 5 := Classical.byContradiction (fun z => r.f3 h28 h56 z)
      have h1291 : L 29 1 := Classical.byContradiction (fun z => r.r h28 h56 n1380 z)
      have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l285 h28 h285 n1225 z n1295)
      have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
      have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
      have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
      have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
      exact r.f7 h23 h29 h38 n235 n291 n384
    · have n28 : (¬ O 28) := h28
      have n1281 : (¬ L 28 1) := fun z => r.o281 z n28
      have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
      have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l225 h22 h225 z n1285 n1295)
      have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
      have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
      by_cases h561 : P 56 1
      · have h1291 : L 29 1 := Classical.byContradiction (fun z => r.l561 h56 h561 n1281 z)
        have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
        have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
        exact r.f7 h23 h29 h38 n235 n291 n384
      · have n561 : (¬ P 56 1) := h561
        have h562 : P 56 2 := Classical.byContradiction (fun z => r.c56 h56 n560 n561 z)
        have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
        have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
        exact r.o582 h1582 n58
  · have n38 : (¬ O 38) := h38
    have n1380 : (¬ L 38 0) := fun z => r.o380 z n38
    have n1383 : (¬ L 38 3) := fun z => r.o383 z n38
    have h1560 : L 56 0 := Classical.byContradiction (fun z => r.l220 h22 h220 n1280 n1380 z n1580)
    have n223 : (¬ P 22 3) := fun z => r.l223 h22 z n1233 n1353 n1383
    have h56 : O 56 := Classical.byContradiction (fun z => r.o560 h1560 z)
    have n560 : (¬ P 56 0) := fun z => r.x560 h1560 z
    by_cases h28 : O 28
    · have h1291 : L 29 1 := Classical.byContradiction (fun z => r.r h28 h56 n1380 z)
      have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
      have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
      exact r.f1 h22 h29 n223 n291
    · have n28 : (¬ O 28) := h28
      have n1281 : (¬ L 28 1) := fun z => r.o281 z n28
      by_cases h561 : P 56 1
      · have h1291 : L 29 1 := Classical.byContradiction (fun z => r.l561 h56 h561 n1281 z)
        have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
        have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
        exact r.f1 h22 h29 n223 n291
      · have n561 : (¬ P 56 1) := h561
        have h562 : P 56 2 := Classical.byContradiction (fun z => r.c56 h56 n560 n561 z)
        have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
        have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
        exact r.o582 h1582 n58

private theorem at38 (r : SignClauses O P L) : (¬ O 38) → False := by
  intro n38
  have n1380 : (¬ L 38 0) := fun z => r.o380 z n38
  have n1383 : (¬ L 38 3) := fun z => r.o383 z n38
  have n1384 : (¬ L 38 4) := fun z => r.o384 z n38
  have h220 : P 22 0 := Classical.byContradiction (fun z => r.a1 z)
  have h233 : P 23 3 := Classical.byContradiction (fun z => r.a2 z)
  have h280 : P 28 0 := Classical.byContradiction (fun z => r.a3 z)
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h580 : P 58 0 := Classical.byContradiction (fun z => r.a6 z)
  have h22 : O 22 := Classical.byContradiction (fun z => (at22 r) z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have n1233 : (¬ L 23 3) := fun z => r.x233 z h233
  have n1280 : (¬ L 28 0) := fun z => r.x280 z h280
  have n1352 : (¬ L 35 2) := fun z => r.x352 z h352
  have n354 : (¬ P 35 4) := fun z => r.l354 h35 z n1384
  have n1580 : (¬ L 58 0) := fun z => r.x580 z h580
  have h1560 : L 56 0 := Classical.byContradiction (fun z => r.l220 h22 h220 n1280 n1380 z n1580)
  have h56 : O 56 := Classical.byContradiction (fun z => r.o560 h1560 z)
  have n560 : (¬ P 56 0) := fun z => r.x560 h1560 z
  by_cases h28 : O 28
  · have h285 : P 28 5 := Classical.byContradiction (fun z => r.f3 h28 h56 z)
    have h1291 : L 29 1 := Classical.byContradiction (fun z => r.r h28 h56 n1380 z)
    have n1285 : (¬ L 28 5) := fun z => r.x285 z h285
    have h29 : O 29 := Classical.byContradiction (fun z => r.o291 h1291 z)
    have n291 : (¬ P 29 1) := fun z => r.x291 h1291 z
    have h223 : P 22 3 := Classical.byContradiction (fun z => r.f1 h22 h29 z n291)
    have h1353 : L 35 3 := Classical.byContradiction (fun z => r.l223 h22 h223 n1233 z n1383)
    have n353 : (¬ P 35 3) := fun z => r.x353 h1353 z
    have h561 : P 56 1 := Classical.byContradiction (fun z => r.p3556 h35 h56 n353 n354 n560 z)
    have n1561 : (¬ L 56 1) := fun z => r.x561 z h561
    have h1235 : L 23 5 := Classical.byContradiction (fun z => r.t h22 h35 h56 n1380 z n1285 n1561)
    have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
    have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
    exact r.f2 h23 h35 n235
  · have n28 : (¬ O 28) := h28
    have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
    by_cases h561 : P 56 1
    · have n1561 : (¬ L 56 1) := fun z => r.x561 z h561
      have h1235 : L 23 5 := Classical.byContradiction (fun z => r.t h22 h35 h56 n1380 z n1285 n1561)
      have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
      have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
      exact r.f2 h23 h35 n235
    · have n561 : (¬ P 56 1) := h561
      have h562 : P 56 2 := Classical.byContradiction (fun z => r.c56 h56 n560 n561 z)
      have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
      have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
      exact r.o582 h1582 n58

private theorem at56 (r : SignClauses O P L) : (¬ O 56) → False := by
  intro n56
  have n1560 : (¬ L 56 0) := fun z => r.o560 z n56
  have n1562 : (¬ L 56 2) := fun z => r.o562 z n56
  have h220 : P 22 0 := Classical.byContradiction (fun z => r.a1 z)
  have h280 : P 28 0 := Classical.byContradiction (fun z => r.a3 z)
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h580 : P 58 0 := Classical.byContradiction (fun z => r.a6 z)
  have h22 : O 22 := Classical.byContradiction (fun z => (at22 r) z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h38 : O 38 := Classical.byContradiction (fun z => (at38 r) z)
  have n1280 : (¬ L 28 0) := fun z => r.x280 z h280
  have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l352 h35 h352 n1562 z)
  have n1580 : (¬ L 58 0) := fun z => r.x580 z h580
  have h58 : O 58 := Classical.byContradiction (fun z => r.o582 h1582 z)
  have n582 : (¬ P 58 2) := fun z => r.x582 h1582 z
  have h1380 : L 38 0 := Classical.byContradiction (fun z => r.l220 h22 h220 n1280 z n1560 n1580)
  have n380 : (¬ P 38 0) := fun z => r.x380 h1380 z
  have h384 : P 38 4 := Classical.byContradiction (fun z => r.f4 h38 n380 z)
  have h354 : P 35 4 := Classical.byContradiction (fun z => r.f6 h35 h38 h58 z n380 n582)
  have h1384 : L 38 4 := Classical.byContradiction (fun z => r.l354 h35 h354 z)
  exact r.x384 h1384 h384

private theorem eitherFace (r : SignClauses O P L) : (¬ O 28) → (¬ O 29) → False := by
  intro n28 n29
  have n1280 : (¬ L 28 0) := fun z => r.o280 z n28
  have n1281 : (¬ L 28 1) := fun z => r.o281 z n28
  have n1291 : (¬ L 29 1) := fun z => r.o291 z n29
  have h220 : P 22 0 := Classical.byContradiction (fun z => r.a1 z)
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h580 : P 58 0 := Classical.byContradiction (fun z => r.a6 z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h38 : O 38 := Classical.byContradiction (fun z => (at38 r) z)
  have h56 : O 56 := Classical.byContradiction (fun z => (at56 r) z)
  have n1220 : (¬ L 22 0) := fun z => r.x220 z h220
  have n561 : (¬ P 56 1) := fun z => r.l561 h56 z n1281 n1291
  have n1580 : (¬ L 58 0) := fun z => r.x580 z h580
  have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
  have n1582 : (¬ L 58 2) := fun z => r.o582 z n58
  have h1562 : L 56 2 := Classical.byContradiction (fun z => r.l352 h35 h352 z n1582)
  have n562 : (¬ P 56 2) := fun z => r.x562 h1562 z
  have h560 : P 56 0 := Classical.byContradiction (fun z => r.c56 h56 z n561 n562)
  have n1560 : (¬ L 56 0) := fun z => r.x560 z h560
  have h1380 : L 38 0 := Classical.byContradiction (fun z => r.l560 h56 h560 n1220 n1280 z n1580)
  have h380 : P 38 0 := Classical.byContradiction (fun z => r.f5 h38 h56 z n1560 n562)
  exact r.x380 h1380 h380

private theorem loss225 (r : SignClauses O P L) : (¬ L 22 5) → False := by
  intro n1225
  have h295 : P 29 5 := Classical.byContradiction (fun z => r.a4 z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h56 : O 56 := Classical.byContradiction (fun z => (at56 r) z)
  have n1295 : (¬ L 29 5) := fun z => r.x295 z h295
  by_cases h28 : O 28
  · have h285 : P 28 5 := Classical.byContradiction (fun z => r.f3 h28 h56 z)
    have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l285 h28 h285 n1225 z n1295)
    have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
    have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
    exact r.f2 h23 h35 n235
  · have n28 : (¬ O 28) := h28
    have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
    have h29 : O 29 := Classical.byContradiction (fun z => (eitherFace r) n28 z)
    have h1235 : L 23 5 := Classical.byContradiction (fun z => r.l295 h29 h295 n1225 z n1285)
    have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
    have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
    exact r.f2 h23 h35 n235

private theorem loss354 (r : SignClauses O P L) : (¬ L 35 4) → False := by
  intro n1354
  have h22 : O 22 := Classical.byContradiction (fun z => (at22 r) z)
  have h38 : O 38 := Classical.byContradiction (fun z => (at38 r) z)
  have h1225 : L 22 5 := Classical.byContradiction (fun z => (loss225 r) z)
  have n225 : (¬ P 22 5) := fun z => r.x225 h1225 z
  have n384 : (¬ P 38 4) := fun z => r.l384 h38 z n1354
  exact r.p2238 h22 h38 n225 n384

private theorem loss380 (r : SignClauses O P L) : (¬ L 38 0) → False := by
  intro n1380
  have h220 : P 22 0 := Classical.byContradiction (fun z => r.a1 z)
  have h280 : P 28 0 := Classical.byContradiction (fun z => r.a3 z)
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h580 : P 58 0 := Classical.byContradiction (fun z => r.a6 z)
  have h22 : O 22 := Classical.byContradiction (fun z => (at22 r) z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h56 : O 56 := Classical.byContradiction (fun z => (at56 r) z)
  have n1280 : (¬ L 28 0) := fun z => r.x280 z h280
  have n1352 : (¬ L 35 2) := fun z => r.x352 z h352
  have n1580 : (¬ L 58 0) := fun z => r.x580 z h580
  have h1560 : L 56 0 := Classical.byContradiction (fun z => r.l220 h22 h220 n1280 n1380 z n1580)
  have n560 : (¬ P 56 0) := fun z => r.x560 h1560 z
  by_cases h28 : O 28
  · have h285 : P 28 5 := Classical.byContradiction (fun z => r.f3 h28 h56 z)
    have n1285 : (¬ L 28 5) := fun z => r.x285 z h285
    by_cases h1582 : L 58 2
    · have h58 : O 58 := Classical.byContradiction (fun z => r.o582 h1582 z)
      have h561 : P 56 1 := Classical.byContradiction (fun z => r.p5658 h56 h58 z)
      have n1561 : (¬ L 56 1) := fun z => r.x561 z h561
      have h1235 : L 23 5 := Classical.byContradiction (fun z => r.t h22 h35 h56 n1380 z n1285 n1561)
      have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
      have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
      exact r.f2 h23 h35 n235
    · have n1582 : (¬ L 58 2) := h1582
      have h1562 : L 56 2 := Classical.byContradiction (fun z => r.l352 h35 h352 z n1582)
      have n562 : (¬ P 56 2) := fun z => r.x562 h1562 z
      have h561 : P 56 1 := Classical.byContradiction (fun z => r.c56 h56 n560 z n562)
      have n1561 : (¬ L 56 1) := fun z => r.x561 z h561
      have h1235 : L 23 5 := Classical.byContradiction (fun z => r.t h22 h35 h56 n1380 z n1285 n1561)
      have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
      have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
      exact r.f2 h23 h35 n235
  · have n28 : (¬ O 28) := h28
    have n1285 : (¬ L 28 5) := fun z => r.o285 z n28
    by_cases h561 : P 56 1
    · have n1561 : (¬ L 56 1) := fun z => r.x561 z h561
      have h1235 : L 23 5 := Classical.byContradiction (fun z => r.t h22 h35 h56 n1380 z n1285 n1561)
      have h23 : O 23 := Classical.byContradiction (fun z => r.o235 h1235 z)
      have n235 : (¬ P 23 5) := fun z => r.x235 h1235 z
      exact r.f2 h23 h35 n235
    · have n561 : (¬ P 56 1) := h561
      have h562 : P 56 2 := Classical.byContradiction (fun z => r.c56 h56 n560 n561 z)
      have n58 : (¬ O 58) := fun z => r.p5658 h56 z n561
      have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
      exact r.o582 h1582 n58

private theorem loss560 (r : SignClauses O P L) : (¬ L 56 0) → False := by
  intro n1560
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h38 : O 38 := Classical.byContradiction (fun z => (at38 r) z)
  have h56 : O 56 := Classical.byContradiction (fun z => (at56 r) z)
  have h1354 : L 35 4 := Classical.byContradiction (fun z => (loss354 r) z)
  have h1380 : L 38 0 := Classical.byContradiction (fun z => (loss380 r) z)
  have n1352 : (¬ L 35 2) := fun z => r.x352 z h352
  have n354 : (¬ P 35 4) := fun z => r.x354 h1354 z
  have n380 : (¬ P 38 0) := fun z => r.x380 h1380 z
  have h562 : P 56 2 := Classical.byContradiction (fun z => r.f5 h38 h56 n380 n1560 z)
  have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l562 h56 h562 n1352 z)
  have h58 : O 58 := Classical.byContradiction (fun z => r.o582 h1582 z)
  have n582 : (¬ P 58 2) := fun z => r.x582 h1582 z
  exact r.f6 h35 h38 h58 n354 n380 n582

private theorem loss562 (r : SignClauses O P L) : (¬ L 56 2) → False := by
  intro n1562
  have h352 : P 35 2 := Classical.byContradiction (fun z => r.a5 z)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h38 : O 38 := Classical.byContradiction (fun z => (at38 r) z)
  have h1354 : L 35 4 := Classical.byContradiction (fun z => (loss354 r) z)
  have h1380 : L 38 0 := Classical.byContradiction (fun z => (loss380 r) z)
  have h1582 : L 58 2 := Classical.byContradiction (fun z => r.l352 h35 h352 n1562 z)
  have n354 : (¬ P 35 4) := fun z => r.x354 h1354 z
  have n380 : (¬ P 38 0) := fun z => r.x380 h1380 z
  have h58 : O 58 := Classical.byContradiction (fun z => r.o582 h1582 z)
  have n582 : (¬ P 58 2) := fun z => r.x582 h1582 z
  exact r.f6 h35 h38 h58 n354 n380 n582

private theorem gain235 (r : SignClauses O P L) : (¬ P 23 5) → False := by
  intro n235
  have h23 : O 23 := Classical.byContradiction (fun z => r.v235 z n235)
  have n35 : (¬ O 35) := fun z => r.f2 h23 z n235
  exact (at35 r) n35

private theorem gain580 (r : SignClauses O P L) : (¬ P 58 0) → False := by
  intro n580
  exact r.a6 n580

private theorem gain582 (r : SignClauses O P L) : (¬ P 58 2) → False := by
  intro n582
  have h58 : O 58 := Classical.byContradiction (fun z => r.v582 z n582)
  have h35 : O 35 := Classical.byContradiction (fun z => (at35 r) z)
  have h38 : O 38 := Classical.byContradiction (fun z => (at38 r) z)
  have h1354 : L 35 4 := Classical.byContradiction (fun z => (loss354 r) z)
  have h1380 : L 38 0 := Classical.byContradiction (fun z => (loss380 r) z)
  have n354 : (¬ P 35 4) := fun z => r.x354 h1354 z
  have n380 : (¬ P 38 0) := fun z => r.x380 h1380 z
  exact r.f6 h35 h38 h58 n354 n380 n582

theorem conclusion (r : SignClauses O P L) :
    O 22 ∧ O 35 ∧ O 38 ∧ O 56 ∧ (O 28 ∨ O 29) ∧
    L 22 5 ∧ L 35 4 ∧ L 38 0 ∧ L 56 0 ∧ L 56 2 ∧ P 23 5 ∧ P 58 0 ∧ P 58 2 :=
  ⟨Classical.byContradiction (at22 r), Classical.byContradiction (at35 r),
   Classical.byContradiction (at38 r), Classical.byContradiction (at56 r),
   Classical.byContradiction (fun h => eitherFace r (fun a => h (.inl a)) (fun b => h (.inr b))),
   Classical.byContradiction (loss225 r), Classical.byContradiction (loss354 r),
   Classical.byContradiction (loss380 r), Classical.byContradiction (loss560 r),
   Classical.byContradiction (loss562 r), Classical.byContradiction (gain235 r),
   Classical.byContradiction (gain580 r), Classical.byContradiction (gain582 r)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``conclusion] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end SignClauses
end Maths.SixSpeciesClassification.Hybrid.Opt1745
