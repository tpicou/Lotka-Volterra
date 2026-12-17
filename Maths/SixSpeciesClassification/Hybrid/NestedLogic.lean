import Maths.SixSpeciesClassification.Hybrid.NestedTable

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

/-! Each field is a sign implication. S records positive mass, N records
positive mass with nonpositive growth. U and V are the two zero switches.
Every elimination below is an ordinary proof by implication. -/
structure Rules (S : ℕ → Prop) (N : ℕ → ℕ → Prop) (U V : Prop) : Prop where
  live : (S 25 → False) → (S 27 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 35 → False) → (S 49 → False) → (S 50 → False) → (S 60 → False) → False
  gain25 : N 25 1 → N 25 2 → N 25 5 → False
  nnn251 : N 25 1 → (S 25 → False) → False
  lack251 : S 25 → (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False
  nnn252 : N 25 2 → (S 25 → False) → False
  lack252 : S 25 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False
  nnn255 : N 25 5 → (S 25 → False) → False
  lack255 : S 25 → (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False
  gain27 : N 27 2 → N 27 5 → False
  nnn272 : N 27 2 → (S 27 → False) → False
  lack272 : S 27 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False
  nnn275 : N 27 5 → (S 27 → False) → False
  lack275 : S 27 → (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False
  gain28 : N 28 0 → N 28 1 → N 28 5 → False
  nnn280 : N 28 0 → (S 28 → False) → False
  lack280 : S 28 → (N 28 0 → False) → (N 30 0 → False) → (N 34 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False
  nnn281 : N 28 1 → (S 28 → False) → False
  lack281 : S 28 → (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False
  nnn285 : N 28 5 → (S 28 → False) → False
  lack285 : S 28 → (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False
  gain30 : N 30 0 → N 30 5 → False
  nnn300 : N 30 0 → (S 30 → False) → False
  lack300 : S 30 → (N 28 0 → False) → (N 30 0 → False) → (N 34 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False
  nnn305 : N 30 5 → (S 30 → False) → False
  lack305 : S 30 → (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False
  lack340 : S 34 → (N 28 0 → False) → (N 30 0 → False) → (N 34 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False
  nnn342 : N 34 2 → (S 34 → False) → False
  lack342 : S 34 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False
  nnn343 : N 34 3 → (S 34 → False) → False
  lack343 : S 34 → (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False
  nnn344 : N 34 4 → (S 34 → False) → False
  lack344 : S 34 → (N 34 4 → False) → (N 35 4 → False) → False
  gain35 : N 35 2 → N 35 3 → N 35 4 → False
  nnn352 : N 35 2 → (S 35 → False) → False
  lack352 : S 35 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False
  nnn353 : N 35 3 → (S 35 → False) → False
  lack353 : S 35 → (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False
  nnn354 : N 35 4 → (S 35 → False) → False
  lack354 : S 35 → (N 34 4 → False) → (N 35 4 → False) → False
  gain49 : N 49 1 → N 49 2 → N 49 3 → False
  nnn491 : N 49 1 → (S 49 → False) → False
  lack491 : S 49 → (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False
  nnn492 : N 49 2 → (S 49 → False) → False
  lack492 : S 49 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False
  nnn493 : N 49 3 → (S 49 → False) → False
  lack493 : S 49 → (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False
  nnn500 : N 50 0 → (S 50 → False) → False
  lack500 : S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 34 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False
  nnn502 : N 50 2 → (S 50 → False) → False
  lack502 : S 50 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False
  nnn503 : N 50 3 → (S 50 → False) → False
  lack503 : S 50 → (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False
  gain60 : N 60 0 → N 60 1 → False
  nnn600 : N 60 0 → (S 60 → False) → False
  lack600 : S 60 → (N 28 0 → False) → (N 30 0 → False) → (N 34 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False
  nnn601 : N 60 1 → (S 60 → False) → False
  lack601 : S 60 → (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False
  pairA : S 25 → S 27 → N 25 1 → False
  pairB : S 28 → S 30 → N 28 1 → False
  pairC : S 49 → S 50 → N 50 0 → N 49 1 → False
  pairE : S 35 → S 49 → N 49 1 → N 35 4 → False
  pair3450 : S 34 → S 50 → N 34 4 → False
  pair5060 : S 50 → S 60 → N 60 1 → N 50 2 → N 50 3 → False
  pair3550 : S 35 → S 50 → N 50 0 → N 35 4 → False
  pair3460 : S 34 → S 60 → N 60 1 → N 34 2 → N 34 3 → N 34 4 → False
  pair2860 : S 28 → S 60 → N 28 5 → False
  f1 : N 34 0 → False
  f2 : N 27 5 → S 34 → False
  f32528 : N 25 2 → S 28 → False
  f32530 : N 25 2 → S 30 → False
  f32728 : N 27 2 → S 28 → False
  f32730 : N 27 2 → S 30 → False
  f42549 : N 25 5 → N 49 3 → False
  f42749 : N 27 5 → N 49 3 → False
  f42750 : N 27 5 → N 50 3 → False
  f42849 : N 28 5 → N 49 3 → False
  f43049 : N 30 5 → N 49 3 → False
  f43050 : N 30 5 → N 50 3 → False
  f528 : S 49 → N 28 0 → N 28 5 → False
  f60 : N 30 0 → S 28 → (N 28 0 → False) → False
  f65 : N 30 5 → S 28 → (N 28 5 → False) → False
  f723435 : N 34 2 → S 35 → (N 35 2 → False) → False
  f723450 : N 34 2 → S 50 → (N 50 2 → False) → False
  f723534 : N 35 2 → S 34 → (N 34 2 → False) → False
  f723550 : N 35 2 → S 50 → (N 50 2 → False) → False
  f724934 : N 49 2 → S 34 → (N 34 2 → False) → False
  f724935 : N 49 2 → S 35 → (N 35 2 → False) → False
  f724950 : N 49 2 → S 50 → (N 50 2 → False) → False
  f725034 : N 50 2 → S 34 → (N 34 2 → False) → False
  f725035 : N 50 2 → S 35 → (N 35 2 → False) → False
  f725049 : N 50 2 → S 49 → (N 49 2 → False) → False
  f733435 : N 34 3 → S 35 → (N 35 3 → False) → False
  f733534 : N 35 3 → S 34 → (N 34 3 → False) → False
  f825 : U → N 25 1 → False
  f828 : U → N 28 1 → False
  f8t : U → N 49 1 → N 60 0 → False
  f10 : N 49 3 → S 60 → False
  f11 : N 50 0 → N 50 3 → False
  f122534 : N 25 1 → S 34 → False
  f122550 : N 25 1 → N 50 3 → False
  f122834 : N 28 1 → S 34 → False
  f122850 : N 28 1 → N 50 3 → False
  f9 : V → S 49 → N 60 0 → False
  switch : (U → False) → (V → False) → False

variable {S : ℕ → Prop} {N : ℕ → ℕ → Prop} {U V : Prop}

theorem Rules.forcec (h : Rules S N U V) : (S 49 → False) → False := by
  intro hs49
  have l15 : (S 25 → False) → (S 27 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → (S 60 → False) → False := fun bs25 bs27 bs28 bs30 bs34 bs35 bs50 bs60 =>
    h.live bs25 bs27 bs28 bs30 bs34 bs35 hs49 bs50 bs60
  have l17 : N 49 2 → False := fun an492 =>
    h.nnn492 an492 hs49
  have l23 : S 27 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as27 bn252 bn272 bn342 bn352 bn502 =>
    h.lack272 as27 bn252 bn272 bn342 bn352 (fun t => l17 t) bn502
  have l64 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → (S 25 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bn342 bn352 bn502 bs25 bs28 bs30 bs34 bs35 bs50 bs60 =>
    l15 bs25 (fun t => l23 t bn252 bn272 bn342 bn352 bn502) bs28 bs30 bs34 bs35 bs50 bs60
  have l142 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (S 25 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bn342 bn352 bs25 bs28 bs30 bs34 bs35 bs50 bs60 =>
    l64 bn252 bn272 bn342 bn352 (fun t => h.nnn502 t bs50) bs25 bs28 bs30 bs34 bs35 bs50 bs60
  have l160 : (N 25 2 → False) → (N 27 2 → False) → (N 35 2 → False) → (S 25 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bn352 bs25 bs28 bs30 bs34 bs35 bs50 bs60 =>
    l142 bn252 bn272 (fun t => h.nnn342 t bs34) bn352 bs25 bs28 bs30 bs34 bs35 bs50 bs60
  have l172 : (N 25 2 → False) → (N 27 2 → False) → (S 25 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bs25 bs28 bs30 bs34 bs35 bs50 bs60 =>
    l160 bn252 bn272 (fun t => h.nnn352 t bs35) bs25 bs28 bs30 bs34 bs35 bs50 bs60
  have l25 : S 35 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as35 bn252 bn272 bn342 bn352 bn502 =>
    h.lack352 as35 bn252 bn272 bn342 bn352 (fun t => l17 t) bn502
  have l134 : S 35 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → False := fun as35 bn252 bn272 bn342 bn352 =>
    l25 as35 bn252 bn272 bn342 bn352 (fun t => h.f725035 t as35 bn352)
  have l153 : S 35 → (N 25 2 → False) → (N 27 2 → False) → (N 35 2 → False) → False := fun as35 bn252 bn272 bn352 =>
    l134 as35 bn252 bn272 (fun t => h.f723435 t as35 bn352) bn352
  have l18 : N 49 3 → False := fun an493 =>
    h.nnn493 an493 hs49
  have l28 : S 35 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun as35 bn343 bn353 bn503 =>
    h.lack353 as35 bn343 bn353 (fun t => l18 t) bn503
  have l86 : S 35 → (N 35 3 → False) → (N 50 3 → False) → False := fun as35 bn353 bn503 =>
    l28 as35 (fun t => h.f733435 t as35 bn353) bn353 bn503
  have l32 : S 35 → (N 35 4 → False) → (S 34 → False) → False := fun as35 bn354 bs34 =>
    h.lack354 as35 (fun t => h.nnn344 t bs34) bn354
  have l48 : N 35 2 → N 35 3 → S 35 → (S 34 → False) → False := fun an352 an353 as35 bs34 =>
    l32 as35 (fun t => h.gain35 an352 an353 t) bs34
  have l94 : N 35 2 → S 35 → (N 50 3 → False) → (S 34 → False) → False := fun an352 as35 bn503 bs34 =>
    l86 as35 (fun t => l48 an352 t as35 bs34) bn503
  have l165 : S 35 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → False := fun as35 bn252 bn272 bn503 bs34 =>
    l153 as35 bn252 bn272 (fun t => l94 t as35 bn503 bs34)
  have l183 : (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 30 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bn503 bs25 bs28 bs30 bs34 bs50 bs60 =>
    l172 bn252 bn272 bs25 bs28 bs30 bs34 (fun t => l165 t bn252 bn272 bn503 bs34) bs50 bs60
  have l6 : S 30 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as30 bn280 bn300 bn500 bn600 =>
    h.lack300 as30 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l53 : S 30 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (S 60 → False) → False := fun as30 bn280 bn300 bn500 bs60 =>
    l6 as30 bn280 bn300 bn500 (fun t => h.nnn600 t bs60)
  have l204 : (N 25 2 → False) → (N 27 2 → False) → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bn280 bn300 bn500 bn503 bs25 bs28 bs34 bs50 bs60 =>
    l183 bn252 bn272 bn503 bs25 bs28 (fun t => l53 t bn280 bn300 bn500 bs60) bs34 bs50 bs60
  have l246 : (N 25 2 → False) → (N 27 2 → False) → (N 28 0 → False) → (N 30 0 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn252 bn272 bn280 bn300 bn503 bs25 bs28 bs34 bs50 bs60 =>
    l204 bn252 bn272 bn280 bn300 (fun t => h.nnn500 t bs50) bn503 bs25 bs28 bs34 bs50 bs60
  have l269 : (N 27 2 → False) → (N 28 0 → False) → (N 30 0 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn272 bn280 bn300 bn503 bs25 bs28 bs34 bs50 bs60 =>
    l246 (fun t => h.nnn252 t bs25) bn272 bn280 bn300 bn503 bs25 bs28 bs34 bs50 bs60
  have l354 : (N 27 2 → False) → (N 30 0 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn272 bn300 bn503 bs25 bs28 bs34 bs50 bs60 =>
    l269 bn272 (fun t => h.nnn280 t bs28) bn300 bn503 bs25 bs28 bs34 bs50 bs60
  have l37 : S 27 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → (S 25 → False) → False := fun as27 bn275 bn285 bn305 bs25 =>
    h.lack275 as27 (fun t => h.nnn255 t bs25) bn275 bn285 bn305
  have l61 : N 27 2 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → (S 25 → False) → False := fun an272 bn275 bn285 bn305 bs25 =>
    h.nnn272 an272 (fun t => l37 t bn275 bn285 bn305 bs25)
  have l114 : N 27 2 → (N 27 5 → False) → (N 28 5 → False) → (S 25 → False) → (S 30 → False) → False := fun an272 bn275 bn285 bs25 bs30 =>
    l61 an272 bn275 bn285 (fun t => h.nnn305 t bs30) bs25
  have l199 : N 27 2 → (N 27 5 → False) → (N 28 5 → False) → (S 25 → False) → False := fun an272 bn275 bn285 bs25 =>
    l114 an272 bn275 bn285 bs25 (fun t => h.f32730 an272 t)
  have l221 : N 27 2 → (N 28 5 → False) → (S 25 → False) → False := fun an272 bn285 bs25 =>
    l199 an272 (fun t => h.gain27 an272 t) bn285 bs25
  have l284 : N 27 2 → (S 25 → False) → (S 28 → False) → False := fun an272 bs25 bs28 =>
    l221 an272 (fun t => h.nnn285 t bs28) bs25
  have l395 : (N 30 0 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn300 bn503 bs25 bs28 bs34 bs50 bs60 =>
    l354 (fun t => l284 t bs25 bs28) bn300 bn503 bs25 bs28 bs34 bs50 bs60
  have l16 : N 49 1 → False := fun an491 =>
    h.nnn491 an491 hs49
  have l19 : S 25 → (N 25 1 → False) → (N 28 1 → False) → (N 60 1 → False) → False := fun as25 bn251 bn281 bn601 =>
    h.lack251 as25 bn251 bn281 (fun t => l16 t) bn601
  have l68 : S 25 → (N 25 1 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as25 bn251 bn601 bs28 =>
    l19 as25 bn251 (fun t => h.nnn281 t bs28) bn601
  have l22 : S 25 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as25 bn252 bn272 bn342 bn352 bn502 =>
    h.lack252 as25 bn252 bn272 bn342 bn352 (fun t => l17 t) bn502
  have l124 : S 25 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (S 50 → False) → False := fun as25 bn252 bn272 bn342 bn352 bs50 =>
    l22 as25 bn252 bn272 bn342 bn352 (fun t => h.nnn502 t bs50)
  have l146 : S 25 → (N 25 2 → False) → (N 27 2 → False) → (N 35 2 → False) → (S 34 → False) → (S 50 → False) → False := fun as25 bn252 bn272 bn352 bs34 bs50 =>
    l124 as25 bn252 bn272 (fun t => h.nnn342 t bs34) bn352 bs50
  have l161 : S 25 → (N 25 2 → False) → (N 27 2 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → False := fun as25 bn252 bn272 bs34 bs35 bs50 =>
    l146 as25 bn252 bn272 (fun t => h.nnn352 t bs35) bs34 bs50
  have l179 : S 25 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun as25 bn252 bn272 bn503 bs34 bs50 =>
    l161 as25 bn252 bn272 bs34 (fun t => l165 t bn252 bn272 bn503 bs34) bs50
  have l35 : N 25 1 → N 25 2 → S 25 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun an251 an252 as25 bn275 bn285 bn305 =>
    h.lack255 as25 (fun t => h.gain25 an251 an252 t) bn275 bn285 bn305
  have l99 : N 25 1 → N 25 2 → S 25 → (N 27 5 → False) → (N 28 5 → False) → (S 30 → False) → False := fun an251 an252 as25 bn275 bn285 bs30 =>
    l35 an251 an252 as25 bn275 bn285 (fun t => h.nnn305 t bs30)
  have l189 : N 25 1 → N 25 2 → S 25 → (N 27 5 → False) → (N 28 5 → False) → False := fun an251 an252 as25 bn275 bn285 =>
    l99 an251 an252 as25 bn275 bn285 (fun t => h.f32530 an252 t)
  have l62 : N 25 1 → N 27 5 → S 25 → False := fun an251 an275 as25 =>
    h.nnn275 an275 (fun t => h.pairA as25 t an251)
  have l217 : N 25 1 → N 25 2 → S 25 → (N 28 5 → False) → False := fun an251 an252 as25 bn285 =>
    l189 an251 an252 as25 (fun t => l62 an251 t as25) bn285
  have l261 : N 25 1 → S 25 → (N 27 2 → False) → (N 28 5 → False) → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun an251 as25 bn272 bn285 bn503 bs34 bs50 =>
    l179 as25 (fun t => l217 an251 t as25 bn285) bn272 bn503 bs34 bs50
  have l290 : N 25 1 → S 25 → (N 27 2 → False) → (N 50 3 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun an251 as25 bn272 bn503 bs28 bs34 bs50 =>
    l261 an251 as25 bn272 (fun t => h.nnn285 t bs28) bn503 bs34 bs50
  have l303 : S 25 → (N 27 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun as25 bn272 bn503 bn601 bs28 bs34 bs50 =>
    l68 as25 (fun t => l290 t as25 bn272 bn503 bs28 bs34 bs50) bn601 bs28
  have l59 : N 25 1 → N 27 2 → S 25 → False := fun an251 an272 as25 =>
    h.nnn272 an272 (fun t => h.pairA as25 t an251)
  have l301 : N 27 2 → S 25 → (N 60 1 → False) → (S 28 → False) → False := fun an272 as25 bn601 bs28 =>
    l68 as25 (fun t => l59 t an272 as25) bn601 bs28
  have l393 : S 25 → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun as25 bn503 bn601 bs28 bs34 bs50 =>
    l303 as25 (fun t => l301 t as25 bn601 bs28) bn503 bn601 bs28 bs34 bs50
  have l417 : (N 30 0 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun bn300 bn503 bn601 bs28 bs34 bs50 bs60 =>
    l395 bn300 bn503 (fun t => l393 t bn503 bn601 bs28 bs34 bs50) bs28 bs34 bs50 bs60
  have l21 : S 60 → (N 25 1 → False) → (N 28 1 → False) → (N 60 1 → False) → False := fun as60 bn251 bn281 bn601 =>
    h.lack601 as60 bn251 bn281 (fun t => l16 t) bn601
  have l77 : S 60 → (N 25 1 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as60 bn251 bn601 bs28 =>
    l21 as60 bn251 (fun t => h.nnn281 t bs28) bn601
  have l316 : S 60 → (N 60 1 → False) → (S 25 → False) → (S 28 → False) → False := fun as60 bn601 bs25 bs28 =>
    l77 as60 (fun t => h.nnn251 t bs25) bn601 bs28
  have l406 : S 60 → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun as60 bn503 bn601 bs28 bs34 bs50 =>
    l316 as60 bn601 (fun t => l393 t bn503 bn601 bs28 bs34 bs50) bs28
  have l434 : (N 30 0 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun bn300 bn503 bn601 bs28 bs34 bs50 =>
    l417 bn300 bn503 bn601 bs28 bs34 bs50 (fun t => l406 t bn503 bn601 bs28 bs34 bs50)
  have l41 : S 30 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → (S 25 → False) → False := fun as30 bn275 bn285 bn305 bs25 =>
    h.lack305 as30 (fun t => h.nnn255 t bs25) bn275 bn285 bn305
  have l106 : N 30 0 → S 30 → (N 27 5 → False) → (N 28 5 → False) → (S 25 → False) → False := fun an300 as30 bn275 bn285 bs25 =>
    l41 as30 bn275 bn285 (fun t => h.gain30 an300 t) bs25
  have l187 : N 30 0 → (N 27 5 → False) → (N 28 5 → False) → (S 25 → False) → False := fun an300 bn275 bn285 bs25 =>
    h.nnn300 an300 (fun t => l106 an300 t bn275 bn285 bs25)
  have l63 : N 27 5 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun an275 bn252 bn272 bn342 bn352 bn502 =>
    h.nnn275 an275 (fun t => l23 t bn252 bn272 bn342 bn352 bn502)
  have l138 : N 27 5 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (S 50 → False) → False := fun an275 bn252 bn272 bn342 bn352 bs50 =>
    l63 an275 bn252 bn272 bn342 bn352 (fun t => h.nnn502 t bs50)
  have l157 : N 27 5 → (N 25 2 → False) → (N 27 2 → False) → (N 35 2 → False) → (S 34 → False) → (S 50 → False) → False := fun an275 bn252 bn272 bn352 bs34 bs50 =>
    l138 an275 bn252 bn272 (fun t => h.nnn342 t bs34) bn352 bs50
  have l170 : N 27 5 → (N 25 2 → False) → (N 27 2 → False) → (S 34 → False) → (S 35 → False) → (S 50 → False) → False := fun an275 bn252 bn272 bs34 bs35 bs50 =>
    l157 an275 bn252 bn272 (fun t => h.nnn352 t bs35) bs34 bs50
  have l182 : N 27 5 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun an275 bn252 bn272 bn503 bs34 bs50 =>
    l170 an275 bn252 bn272 bs34 (fun t => l165 t bn252 bn272 bn503 bs34) bs50
  have l213 : N 30 0 → (N 25 2 → False) → (N 27 2 → False) → (N 28 5 → False) → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 bn252 bn272 bn285 bn503 bs25 bs34 bs50 =>
    l187 an300 (fun t => l182 t bn252 bn272 bn503 bs34 bs50) bn285 bs25
  have l268 : N 30 0 → (N 27 2 → False) → (N 28 5 → False) → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 bn272 bn285 bn503 bs25 bs34 bs50 =>
    l213 an300 (fun t => h.nnn252 t bs25) bn272 bn285 bn503 bs25 bs34 bs50
  have l295 : N 30 0 → (N 27 2 → False) → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 bn272 bn503 bs25 bs28 bs34 bs50 =>
    l268 an300 bn272 (fun t => h.nnn285 t bs28) bn503 bs25 bs34 bs50
  have l185 : N 27 2 → N 30 0 → False := fun an272 an300 =>
    h.nnn300 an300 (fun t => h.f32730 an272 t)
  have l391 : N 30 0 → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 bn503 bs25 bs28 bs34 bs50 =>
    l295 an300 (fun t => l185 t an300) bn503 bs25 bs28 bs34 bs50
  have l184 : N 25 2 → N 30 0 → False := fun an252 an300 =>
    h.nnn300 an300 (fun t => h.f32530 an252 t)
  have l260 : N 30 0 → S 25 → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 as25 bn272 bn503 bs34 bs50 =>
    l179 as25 (fun t => l184 t an300) bn272 bn503 bs34 bs50
  have l380 : N 30 0 → S 25 → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 as25 bn503 bs34 bs50 =>
    l260 an300 as25 (fun t => l185 t an300) bn503 bs34 bs50
  have l414 : N 30 0 → (N 50 3 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 bn503 bs28 bs34 bs50 =>
    l391 an300 bn503 (fun t => l380 an300 t bn503 bs34 bs50) bs28 bs34 bs50
  have l448 : (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun bn503 bn601 bs28 bs34 bs50 =>
    l434 (fun t => l414 t bn503 bs28 bs34 bs50) bn503 bn601 bs28 bs34 bs50
  have l8 : S 34 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as34 bn280 bn300 bn500 bn600 =>
    h.lack340 as34 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l55 : S 34 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (S 60 → False) → False := fun as34 bn280 bn300 bn500 bs60 =>
    l8 as34 bn280 bn300 bn500 (fun t => h.nnn600 t bs60)
  have l235 : S 34 → (N 28 0 → False) → (N 30 0 → False) → (S 50 → False) → (S 60 → False) → False := fun as34 bn280 bn300 bs50 bs60 =>
    l55 as34 bn280 bn300 (fun t => h.nnn500 t bs50) bs60
  have l345 : S 34 → (N 30 0 → False) → (S 28 → False) → (S 50 → False) → (S 60 → False) → False := fun as34 bn300 bs28 bs50 bs60 =>
    l235 as34 (fun t => h.nnn280 t bs28) bn300 bs50 bs60
  have l79 : S 34 → S 60 → (N 25 1 → False) → (N 60 1 → False) → False := fun as34 as60 bn251 bn601 =>
    l21 as60 bn251 (fun t => h.f122834 t as34) bn601
  have l323 : S 34 → S 60 → (N 60 1 → False) → False := fun as34 as60 bn601 =>
    l79 as34 as60 (fun t => h.f122534 t as34) bn601
  have l425 : S 34 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → (S 50 → False) → False := fun as34 bn300 bn601 bs28 bs50 =>
    l345 as34 bn300 bs28 bs50 (fun t => l323 as34 t bn601)
  have l211 : N 30 0 → S 34 → (N 28 5 → False) → (S 25 → False) → False := fun an300 as34 bn285 bs25 =>
    l187 an300 (fun t => h.f2 t as34) bn285 bs25
  have l276 : N 30 0 → S 34 → (S 25 → False) → (S 28 → False) → False := fun an300 as34 bs25 bs28 =>
    l211 an300 as34 (fun t => h.nnn285 t bs28) bs25
  have l70 : S 25 → S 34 → (N 25 1 → False) → (N 60 1 → False) → False := fun as25 as34 bn251 bn601 =>
    l19 as25 bn251 (fun t => h.f122834 t as34) bn601
  have l304 : S 25 → S 34 → (N 60 1 → False) → False := fun as25 as34 bn601 =>
    l70 as25 as34 (fun t => h.f122534 t as34) bn601
  have l399 : N 30 0 → S 34 → (N 60 1 → False) → (S 28 → False) → False := fun an300 as34 bn601 bs28 =>
    l276 an300 as34 (fun t => l304 t as34 bn601) bs28
  have l441 : S 34 → (N 60 1 → False) → (S 28 → False) → (S 50 → False) → False := fun as34 bn601 bs28 bs50 =>
    l425 as34 (fun t => l399 t as34 bn601 bs28) bn601 bs28 bs50
  have l457 : (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 50 → False) → False := fun bn503 bn601 bs28 bs50 =>
    l448 bn503 bn601 bs28 (fun t => l441 t bn601 bs28 bs50) bs50
  have l14 : S 60 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as60 bn280 bn300 bn500 bn600 =>
    h.lack600 as60 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l58 : N 60 1 → S 60 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → False := fun an601 as60 bn280 bn300 bn500 =>
    l14 as60 bn280 bn300 bn500 (fun t => h.gain60 t an601)
  have l242 : N 60 1 → S 60 → (N 28 0 → False) → (N 30 0 → False) → (S 50 → False) → False := fun an601 as60 bn280 bn300 bs50 =>
    l58 an601 as60 bn280 bn300 (fun t => h.nnn500 t bs50)
  have l352 : N 60 1 → S 60 → (N 30 0 → False) → (S 28 → False) → (S 50 → False) → False := fun an601 as60 bn300 bs28 bs50 =>
    l242 an601 as60 (fun t => h.nnn280 t bs28) bn300 bs50
  have l418 : N 60 1 → (N 30 0 → False) → (S 28 → False) → (S 50 → False) → False := fun an601 bn300 bs28 bs50 =>
    h.nnn601 an601 (fun t => l352 an601 t bn300 bs28 bs50)
  have l438 : N 60 1 → (N 50 3 → False) → (S 28 → False) → (S 34 → False) → (S 50 → False) → False := fun an601 bn503 bs28 bs34 bs50 =>
    l418 an601 (fun t => l414 t bn503 bs28 bs34 bs50) bs28 bs50
  have l24 : S 34 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as34 bn252 bn272 bn342 bn352 bn502 =>
    h.lack342 as34 bn252 bn272 bn342 bn352 (fun t => l17 t) bn502
  have l130 : S 34 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → False := fun as34 bn252 bn272 bn342 bn352 =>
    l24 as34 bn252 bn272 bn342 bn352 (fun t => h.f725034 t as34 bn342)
  have l27 : S 34 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun as34 bn343 bn353 bn503 =>
    h.lack343 as34 bn343 bn353 (fun t => l18 t) bn503
  have l31 : N 34 2 → N 34 3 → N 60 1 → S 34 → S 60 → (N 35 4 → False) → False := fun an342 an343 an601 as34 as60 bn354 =>
    h.lack344 as34 (fun t => h.pair3460 as34 as60 an601 an342 an343 t) bn354
  have l46 : N 34 2 → N 34 3 → N 60 1 → S 34 → S 60 → (S 35 → False) → False := fun an342 an343 an601 as34 as60 bs35 =>
    l31 an342 an343 an601 as34 as60 (fun t => h.nnn354 t bs35)
  have l84 : N 34 2 → N 60 1 → S 34 → S 60 → (N 35 3 → False) → (N 50 3 → False) → (S 35 → False) → False := fun an342 an601 as34 as60 bn353 bn503 bs35 =>
    l27 as34 (fun t => l46 an342 t an601 as34 as60 bs35) bn353 bn503
  have l90 : N 34 2 → N 60 1 → S 34 → S 60 → (N 50 3 → False) → (S 35 → False) → False := fun an342 an601 as34 as60 bn503 bs35 =>
    l84 an342 an601 as34 as60 (fun t => h.nnn353 t bs35) bn503 bs35
  have l150 : N 60 1 → S 34 → S 60 → (N 25 2 → False) → (N 27 2 → False) → (N 35 2 → False) → (N 50 3 → False) → (S 35 → False) → False := fun an601 as34 as60 bn252 bn272 bn352 bn503 bs35 =>
    l130 as34 bn252 bn272 (fun t => l90 t an601 as34 as60 bn503 bs35) bn352
  have l163 : N 60 1 → S 34 → S 60 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → (S 35 → False) → False := fun an601 as34 as60 bn252 bn272 bn503 bs35 =>
    l150 an601 as34 as60 bn252 bn272 (fun t => h.nnn352 t bs35) bn503 bs35
  have l45 : N 34 2 → N 34 3 → N 35 2 → N 35 3 → N 60 1 → S 34 → S 60 → False := fun an342 an343 an352 an353 an601 as34 as60 =>
    l31 an342 an343 an601 as34 as60 (fun t => h.gain35 an352 an353 t)
  have l81 : N 34 2 → N 35 2 → N 35 3 → N 60 1 → S 34 → S 60 → False := fun an342 an352 an353 an601 as34 as60 =>
    h.f733534 an353 as34 (fun t => l45 an342 t an352 an353 an601 as34 as60)
  have l95 : N 34 2 → N 35 2 → N 60 1 → S 34 → S 35 → S 60 → (N 50 3 → False) → False := fun an342 an352 an601 as34 as35 as60 bn503 =>
    l86 as35 (fun t => l81 an342 an352 t an601 as34 as60) bn503
  have l144 : N 35 2 → N 60 1 → S 34 → S 35 → S 60 → (N 50 3 → False) → False := fun an352 an601 as34 as35 as60 bn503 =>
    h.f723534 an352 as34 (fun t => l95 t an352 an601 as34 as35 as60 bn503)
  have l167 : N 60 1 → S 34 → S 35 → S 60 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → False := fun an601 as34 as35 as60 bn252 bn272 bn503 =>
    l153 as35 bn252 bn272 (fun t => l144 t an601 as34 as35 as60 bn503)
  have l181 : N 60 1 → S 34 → S 60 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → False := fun an601 as34 as60 bn252 bn272 bn503 =>
    l163 an601 as34 as60 bn252 bn272 bn503 (fun t => l167 an601 as34 t as60 bn252 bn272 bn503)
  have l264 : N 30 0 → N 60 1 → S 34 → S 60 → (N 27 2 → False) → (N 50 3 → False) → False := fun an300 an601 as34 as60 bn272 bn503 =>
    l181 an601 as34 as60 (fun t => l184 t an300) bn272 bn503
  have l387 : N 30 0 → N 60 1 → S 34 → S 60 → (N 50 3 → False) → False := fun an300 an601 as34 as60 bn503 =>
    l264 an300 an601 as34 as60 (fun t => l185 t an300) bn503
  have l423 : N 30 0 → N 60 1 → S 34 → (N 50 3 → False) → False := fun an300 an601 as34 bn503 =>
    h.nnn601 an601 (fun t => l387 an300 an601 as34 t bn503)
  have l439 : N 60 1 → S 34 → (N 50 3 → False) → (S 28 → False) → (S 50 → False) → False := fun an601 as34 bn503 bs28 bs50 =>
    l418 an601 (fun t => l423 t an601 as34 bn503) bs28 bs50
  have l455 : N 60 1 → (N 50 3 → False) → (S 28 → False) → (S 50 → False) → False := fun an601 bn503 bs28 bs50 =>
    l438 an601 bn503 bs28 (fun t => l439 an601 t bn503 bs28 bs50) bs50
  have l462 : (N 50 3 → False) → (S 28 → False) → (S 50 → False) → False := fun bn503 bs28 bs50 =>
    l457 bn503 (fun t => l455 t bn503 bs28 bs50) bs28 bs50
  have l3 : S 28 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as28 bn280 bn300 bn500 bn600 =>
    h.lack280 as28 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l51 : S 28 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (S 60 → False) → False := fun as28 bn280 bn300 bn500 bs60 =>
    l3 as28 bn280 bn300 bn500 (fun t => h.nnn600 t bs60)
  have l228 : S 28 → (N 28 0 → False) → (N 30 0 → False) → (S 50 → False) → (S 60 → False) → False := fun as28 bn280 bn300 bs50 bs60 =>
    l51 as28 bn280 bn300 (fun t => h.nnn500 t bs50) bs60
  have l39 : S 28 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → (S 25 → False) → False := fun as28 bn275 bn285 bn305 bs25 =>
    h.lack285 as28 (fun t => h.nnn255 t bs25) bn275 bn285 bn305
  have l105 : S 28 → (N 27 5 → False) → (N 28 5 → False) → (S 25 → False) → False := fun as28 bn275 bn285 bs25 =>
    l39 as28 bn275 bn285 (fun t => h.f65 t as28 bn285) bs25
  have l209 : S 28 → (N 25 2 → False) → (N 27 2 → False) → (N 28 5 → False) → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 bn252 bn272 bn285 bn503 bs25 bs34 bs50 =>
    l105 as28 (fun t => l182 t bn252 bn272 bn503 bs34 bs50) bn285 bs25
  have l266 : S 28 → (N 27 2 → False) → (N 28 5 → False) → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 bn272 bn285 bn503 bs25 bs34 bs50 =>
    l209 as28 (fun t => h.nnn252 t bs25) bn272 bn285 bn503 bs25 bs34 bs50
  have l20 : S 28 → (N 25 1 → False) → (N 28 1 → False) → (N 60 1 → False) → False := fun as28 bn251 bn281 bn601 =>
    h.lack281 as28 bn251 bn281 (fun t => l16 t) bn601
  have l72 : N 28 0 → N 28 5 → S 28 → (N 25 1 → False) → (N 60 1 → False) → False := fun an280 an285 as28 bn251 bn601 =>
    l20 as28 bn251 (fun t => h.gain28 an280 t an285) bn601
  have l293 : N 28 0 → S 28 → (N 25 1 → False) → (N 27 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun an280 as28 bn251 bn272 bn503 bn601 bs25 bs34 bs50 =>
    l266 as28 bn272 (fun t => l72 an280 t as28 bn251 bn601) bn503 bs25 bs34 bs50
  have l336 : N 28 0 → S 28 → (N 27 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun an280 as28 bn272 bn503 bn601 bs25 bs34 bs50 =>
    l293 an280 as28 (fun t => h.nnn251 t bs25) bn272 bn503 bn601 bs25 bs34 bs50
  have l341 : S 28 → (N 27 2 → False) → (N 30 0 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun as28 bn272 bn300 bn503 bn601 bs25 bs34 bs50 bs60 =>
    l228 as28 (fun t => l336 t as28 bn272 bn503 bn601 bs25 bs34 bs50) bn300 bs50 bs60
  have l394 : S 28 → (N 30 0 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun as28 bn300 bn503 bn601 bs25 bs34 bs50 bs60 =>
    l341 as28 (fun t => h.f32728 t as28) bn300 bn503 bn601 bs25 bs34 bs50 bs60
  have l259 : S 25 → S 28 → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun as25 as28 bn272 bn503 bs34 bs50 =>
    l179 as25 (fun t => h.f32528 t as28) bn272 bn503 bs34 bs50
  have l378 : S 25 → S 28 → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun as25 as28 bn503 bs34 bs50 =>
    l259 as25 as28 (fun t => h.f32728 t as28) bn503 bs34 bs50
  have l416 : S 28 → (N 30 0 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → (S 50 → False) → (S 60 → False) → False := fun as28 bn300 bn503 bn601 bs34 bs50 bs60 =>
    l394 as28 bn300 bn503 bn601 (fun t => l378 t as28 bn503 bs34 bs50) bs34 bs50 bs60
  have l292 : S 28 → S 60 → (N 27 2 → False) → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 as60 bn272 bn503 bs25 bs34 bs50 =>
    l266 as28 bn272 (fun t => h.pair2860 as28 as60 t) bn503 bs25 bs34 bs50
  have l389 : S 28 → S 60 → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 as60 bn503 bs25 bs34 bs50 =>
    l292 as28 as60 (fun t => h.f32728 t as28) bn503 bs25 bs34 bs50
  have l412 : S 28 → S 60 → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 as60 bn503 bs34 bs50 =>
    l389 as28 as60 bn503 (fun t => l378 t as28 bn503 bs34 bs50) bs34 bs50
  have l433 : S 28 → (N 30 0 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 bn300 bn503 bn601 bs34 bs50 =>
    l416 as28 bn300 bn503 bn601 bs34 bs50 (fun t => l412 as28 t bn503 bs34 bs50)
  have l73 : S 28 → S 30 → (N 25 1 → False) → (N 60 1 → False) → False := fun as28 as30 bn251 bn601 =>
    l20 as28 bn251 (fun t => h.pairB as28 as30 t) bn601
  have l186 : N 30 0 → S 28 → (N 25 1 → False) → (N 60 1 → False) → False := fun an300 as28 bn251 bn601 =>
    h.nnn300 an300 (fun t => l73 as28 t bn251 bn601)
  have l329 : N 30 0 → S 28 → (N 60 1 → False) → (S 25 → False) → False := fun an300 as28 bn601 bs25 =>
    l186 an300 as28 (fun t => h.nnn251 t bs25) bn601
  have l409 : N 30 0 → S 28 → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → (S 50 → False) → False := fun an300 as28 bn503 bn601 bs34 bs50 =>
    l329 an300 as28 bn601 (fun t => l378 t as28 bn503 bs34 bs50)
  have l447 : S 28 → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → (S 50 → False) → False := fun as28 bn503 bn601 bs34 bs50 =>
    l433 as28 (fun t => l409 t as28 bn503 bn601 bs34 bs50) bn503 bn601 bs34 bs50
  have l74 : S 28 → S 34 → (N 25 1 → False) → (N 60 1 → False) → False := fun as28 as34 bn251 bn601 =>
    l20 as28 bn251 (fun t => h.f122834 t as34) bn601
  have l310 : S 28 → S 34 → (N 60 1 → False) → False := fun as28 as34 bn601 =>
    l74 as28 as34 (fun t => h.f122534 t as34) bn601
  have l456 : S 28 → (N 50 3 → False) → (N 60 1 → False) → (S 50 → False) → False := fun as28 bn503 bn601 bs50 =>
    l447 as28 bn503 bn601 (fun t => l310 as28 t bn601) bs50
  have l424 : N 60 1 → S 28 → (N 50 3 → False) → (S 34 → False) → (S 50 → False) → False := fun an601 as28 bn503 bs34 bs50 =>
    h.nnn601 an601 (fun t => l412 as28 t bn503 bs34 bs50)
  have l263 : N 60 1 → S 28 → S 34 → S 60 → (N 27 2 → False) → (N 50 3 → False) → False := fun an601 as28 as34 as60 bn272 bn503 =>
    l181 an601 as34 as60 (fun t => h.f32528 t as28) bn272 bn503
  have l385 : N 60 1 → S 28 → S 34 → S 60 → (N 50 3 → False) → False := fun an601 as28 as34 as60 bn503 =>
    l263 an601 as28 as34 as60 (fun t => h.f32728 t as28) bn503
  have l422 : N 60 1 → S 28 → S 34 → (N 50 3 → False) → False := fun an601 as28 as34 bn503 =>
    h.nnn601 an601 (fun t => l385 an601 as28 as34 t bn503)
  have l453 : N 60 1 → S 28 → (N 50 3 → False) → (S 50 → False) → False := fun an601 as28 bn503 bs50 =>
    l424 an601 as28 bn503 (fun t => l422 an601 as28 t bn503) bs50
  have l461 : S 28 → (N 50 3 → False) → (S 50 → False) → False := fun as28 bn503 bs50 =>
    l456 as28 bn503 (fun t => l453 t as28 bn503 bs50) bs50
  have l465 : (N 50 3 → False) → (S 50 → False) → False := fun bn503 bs50 =>
    l462 bn503 (fun t => l461 t bn503 bs50) bs50
  have l467 : (S 50 → False) → False := fun bs50 =>
    l465 (fun t => h.nnn503 t bs50) bs50
  have l29 : S 50 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun as50 bn343 bn353 bn503 =>
    h.lack503 as50 bn343 bn353 (fun t => l18 t) bn503
  have l87 : S 50 → (N 35 3 → False) → (N 50 3 → False) → (S 34 → False) → False := fun as50 bn353 bn503 bs34 =>
    l29 as50 (fun t => h.nnn343 t bs34) bn353 bn503
  have l96 : S 50 → (N 50 3 → False) → (S 34 → False) → (S 35 → False) → False := fun as50 bn503 bs34 bs35 =>
    l87 as50 (fun t => h.nnn353 t bs35) bn503 bs34
  have l177 : S 50 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → False := fun as50 bn252 bn272 bn503 bs34 =>
    l96 as50 bn503 bs34 (fun t => l165 t bn252 bn272 bn503 bs34)
  have l255 : S 50 → (N 27 2 → False) → (N 50 3 → False) → (S 25 → False) → (S 34 → False) → False := fun as50 bn272 bn503 bs25 bs34 =>
    l177 as50 (fun t => h.nnn252 t bs25) bn272 bn503 bs34
  have l372 : S 50 → (N 50 3 → False) → (S 25 → False) → (S 28 → False) → (S 34 → False) → False := fun as50 bn503 bs25 bs28 bs34 =>
    l255 as50 (fun t => l284 t bs25 bs28) bn503 bs25 bs34
  have l258 : N 25 1 → S 25 → S 50 → (N 27 2 → False) → (N 28 5 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an251 as25 as50 bn272 bn285 bn503 bs34 =>
    l177 as50 (fun t => l217 an251 t as25 bn285) bn272 bn503 bs34
  have l288 : N 25 1 → S 25 → S 50 → (N 27 2 → False) → (N 50 3 → False) → (S 28 → False) → (S 34 → False) → False := fun an251 as25 as50 bn272 bn503 bs28 bs34 =>
    l258 an251 as25 as50 bn272 (fun t => h.nnn285 t bs28) bn503 bs34
  have l302 : S 25 → S 50 → (N 27 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → False := fun as25 as50 bn272 bn503 bn601 bs28 bs34 =>
    l68 as25 (fun t => l288 t as25 as50 bn272 bn503 bs28 bs34) bn601 bs28
  have l392 : S 25 → S 50 → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → False := fun as25 as50 bn503 bn601 bs28 bs34 =>
    l302 as25 as50 (fun t => l301 t as25 bn601 bs28) bn503 bn601 bs28 bs34
  have l411 : S 50 → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → False := fun as50 bn503 bn601 bs28 bs34 =>
    l372 as50 bn503 (fun t => l392 t as50 bn503 bn601 bs28 bs34) bs28 bs34
  have l30 : S 34 → S 50 → (N 35 4 → False) → False := fun as34 as50 bn354 =>
    h.lack344 as34 (fun t => h.pair3450 as34 as50 t) bn354
  have l43 : S 34 → S 50 → (S 35 → False) → False := fun as34 as50 bs35 =>
    l30 as34 as50 (fun t => h.nnn354 t bs35)
  have l44 : N 50 0 → S 34 → S 35 → S 50 → False := fun an500 as34 as35 as50 =>
    l30 as34 as50 (fun t => h.pair3550 as35 as50 an500 t)
  have l173 : N 50 0 → S 34 → S 50 → False := fun an500 as34 as50 =>
    l43 as34 as50 (fun t => l44 an500 as34 t as50)
  have l237 : S 34 → S 50 → (N 28 0 → False) → (N 30 0 → False) → (S 60 → False) → False := fun as34 as50 bn280 bn300 bs60 =>
    l55 as34 bn280 bn300 (fun t => l173 t as34 as50) bs60
  have l347 : S 34 → S 50 → (N 30 0 → False) → (S 28 → False) → (S 60 → False) → False := fun as34 as50 bn300 bs28 bs60 =>
    l237 as34 as50 (fun t => h.nnn280 t bs28) bn300 bs60
  have l429 : S 34 → S 50 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as34 as50 bn300 bn601 bs28 =>
    l347 as34 as50 bn300 bs28 (fun t => l323 as34 t bn601)
  have l444 : S 34 → S 50 → (N 60 1 → False) → (S 28 → False) → False := fun as34 as50 bn601 bs28 =>
    l429 as34 as50 (fun t => l399 t as34 bn601 bs28) bn601 bs28
  have l452 : S 50 → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as50 bn503 bn601 bs28 =>
    l411 as50 bn503 bn601 bs28 (fun t => l444 t as50 bn601 bs28)
  have l11 : S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as50 bn280 bn300 bn500 bn600 =>
    h.lack500 as50 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l56 : N 60 1 → S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → False := fun an601 as50 bn280 bn300 bn500 =>
    l11 as50 bn280 bn300 bn500 (fun t => h.gain60 t an601)
  have l49 : N 50 0 → S 35 → S 50 → (S 34 → False) → False := fun an500 as35 as50 bs34 =>
    l32 as35 (fun t => h.pair3550 as35 as50 an500 t) bs34
  have l176 : N 50 0 → S 50 → (N 50 3 → False) → (S 34 → False) → False := fun an500 as50 bn503 bs34 =>
    l96 as50 bn503 bs34 (fun t => l49 an500 t as50 bs34)
  have l239 : N 60 1 → S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an601 as50 bn280 bn300 bn503 bs34 =>
    l56 an601 as50 bn280 bn300 (fun t => l176 t as50 bn503 bs34)
  have l349 : N 60 1 → S 50 → (N 30 0 → False) → (N 50 3 → False) → (S 28 → False) → (S 34 → False) → False := fun an601 as50 bn300 bn503 bs28 bs34 =>
    l239 an601 as50 (fun t => h.nnn280 t bs28) bn300 bn503 bs34
  have l257 : N 30 0 → S 50 → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an300 as50 bn272 bn503 bs34 =>
    l177 as50 (fun t => l184 t an300) bn272 bn503 bs34
  have l375 : N 30 0 → S 50 → (N 50 3 → False) → (S 34 → False) → False := fun an300 as50 bn503 bs34 =>
    l257 an300 as50 (fun t => l185 t an300) bn503 bs34
  have l437 : N 60 1 → S 50 → (N 50 3 → False) → (S 28 → False) → (S 34 → False) → False := fun an601 as50 bn503 bs28 bs34 =>
    l349 an601 as50 (fun t => l375 t as50 bn503 bs34) bn503 bs28 bs34
  have l54 : N 60 1 → S 34 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → False := fun an601 as34 bn280 bn300 bn500 =>
    l8 as34 bn280 bn300 bn500 (fun t => h.gain60 t an601)
  have l234 : N 60 1 → S 34 → S 50 → (N 28 0 → False) → (N 30 0 → False) → False := fun an601 as34 as50 bn280 bn300 =>
    l54 an601 as34 bn280 bn300 (fun t => l173 t as34 as50)
  have l344 : N 60 1 → S 34 → S 50 → (N 30 0 → False) → (S 28 → False) → False := fun an601 as34 as50 bn300 bs28 =>
    l234 an601 as34 as50 (fun t => h.nnn280 t bs28) bn300
  have l42 : N 35 2 → N 35 3 → S 34 → S 50 → False := fun an352 an353 as34 as50 =>
    l30 as34 as50 (fun t => h.gain35 an352 an353 t)
  have l93 : N 35 2 → S 34 → S 35 → S 50 → (N 50 3 → False) → False := fun an352 as34 as35 as50 bn503 =>
    l86 as35 (fun t => l42 an352 t as34 as50) bn503
  have l164 : S 34 → S 35 → S 50 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → False := fun as34 as35 as50 bn252 bn272 bn503 =>
    l153 as35 bn252 bn272 (fun t => l93 t as34 as35 as50 bn503)
  have l174 : S 34 → S 50 → (N 25 2 → False) → (N 27 2 → False) → (N 50 3 → False) → False := fun as34 as50 bn252 bn272 bn503 =>
    l43 as34 as50 (fun t => l164 as34 t as50 bn252 bn272 bn503)
  have l253 : N 30 0 → S 34 → S 50 → (N 27 2 → False) → (N 50 3 → False) → False := fun an300 as34 as50 bn272 bn503 =>
    l174 as34 as50 (fun t => l184 t an300) bn272 bn503
  have l367 : N 30 0 → S 34 → S 50 → (N 50 3 → False) → False := fun an300 as34 as50 bn503 =>
    l253 an300 as34 as50 (fun t => l185 t an300) bn503
  have l435 : N 60 1 → S 34 → S 50 → (N 50 3 → False) → (S 28 → False) → False := fun an601 as34 as50 bn503 bs28 =>
    l344 an601 as34 as50 (fun t => l367 t as34 as50 bn503) bs28
  have l454 : N 60 1 → S 50 → (N 50 3 → False) → (S 28 → False) → False := fun an601 as50 bn503 bs28 =>
    l437 an601 as50 bn503 bs28 (fun t => l435 an601 t as50 bn503 bs28)
  have l460 : S 50 → (N 50 3 → False) → (S 28 → False) → False := fun as50 bn503 bs28 =>
    l452 as50 bn503 (fun t => l454 t as50 bn503 bs28) bs28
  have l256 : S 28 → S 50 → (N 27 2 → False) → (N 50 3 → False) → (S 34 → False) → False := fun as28 as50 bn272 bn503 bs34 =>
    l177 as50 (fun t => h.f32528 t as28) bn272 bn503 bs34
  have l373 : S 28 → S 50 → (N 50 3 → False) → (S 34 → False) → False := fun as28 as50 bn503 bs34 =>
    l256 as28 as50 (fun t => h.f32728 t as28) bn503 bs34
  have l252 : S 28 → S 34 → S 50 → (N 27 2 → False) → (N 50 3 → False) → False := fun as28 as34 as50 bn272 bn503 =>
    l174 as34 as50 (fun t => h.f32528 t as28) bn272 bn503
  have l365 : S 28 → S 34 → S 50 → (N 50 3 → False) → False := fun as28 as34 as50 bn503 =>
    l252 as28 as34 as50 (fun t => h.f32728 t as28) bn503
  have l450 : S 28 → S 50 → (N 50 3 → False) → False := fun as28 as50 bn503 =>
    l373 as28 as50 bn503 (fun t => l365 as28 t as50 bn503)
  have l464 : S 50 → (N 50 3 → False) → False := fun as50 bn503 =>
    l460 as50 bn503 (fun t => l450 t as50 bn503)
  have l57 : S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (S 60 → False) → False := fun as50 bn280 bn300 bn500 bs60 =>
    l11 as50 bn280 bn300 bn500 (fun t => h.nnn600 t bs60)
  have l240 : N 50 3 → S 50 → (N 28 0 → False) → (N 30 0 → False) → (S 60 → False) → False := fun an503 as50 bn280 bn300 bs60 =>
    l57 as50 bn280 bn300 (fun t => h.f11 t an503) bs60
  have l350 : N 50 3 → S 50 → (N 30 0 → False) → (S 28 → False) → (S 60 → False) → False := fun an503 as50 bn300 bs28 bs60 =>
    l240 an503 as50 (fun t => h.nnn280 t bs28) bn300 bs60
  have l80 : N 50 3 → S 60 → (N 25 1 → False) → (N 60 1 → False) → False := fun an503 as60 bn251 bn601 =>
    l21 as60 bn251 (fun t => h.f122850 t an503) bn601
  have l327 : N 50 3 → S 60 → (N 60 1 → False) → False := fun an503 as60 bn601 =>
    l80 an503 as60 (fun t => h.f122550 t an503) bn601
  have l432 : N 50 3 → S 50 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun an503 as50 bn300 bn601 bs28 =>
    l350 an503 as50 bn300 bs28 (fun t => l327 an503 t bn601)
  have l212 : N 30 0 → N 50 3 → (N 28 5 → False) → (S 25 → False) → False := fun an300 an503 bn285 bs25 =>
    l187 an300 (fun t => h.f42750 t an503) bn285 bs25
  have l280 : N 30 0 → N 50 3 → (S 25 → False) → (S 28 → False) → False := fun an300 an503 bs25 bs28 =>
    l212 an300 an503 (fun t => h.nnn285 t bs28) bs25
  have l71 : N 50 3 → S 25 → (N 25 1 → False) → (N 60 1 → False) → False := fun an503 as25 bn251 bn601 =>
    l19 as25 bn251 (fun t => h.f122850 t an503) bn601
  have l307 : N 50 3 → S 25 → (N 60 1 → False) → False := fun an503 as25 bn601 =>
    l71 an503 as25 (fun t => h.f122550 t an503) bn601
  have l401 : N 30 0 → N 50 3 → (N 60 1 → False) → (S 28 → False) → False := fun an300 an503 bn601 bs28 =>
    l280 an300 an503 (fun t => l307 an503 t bn601) bs28
  have l446 : N 50 3 → S 50 → (N 60 1 → False) → (S 28 → False) → False := fun an503 as50 bn601 bs28 =>
    l432 an503 as50 (fun t => l401 t an503 bn601 bs28) bn601 bs28
  have l243 : N 50 3 → N 60 1 → S 60 → (N 28 0 → False) → (N 30 0 → False) → False := fun an503 an601 as60 bn280 bn300 =>
    l58 an601 as60 bn280 bn300 (fun t => h.f11 t an503)
  have l353 : N 50 3 → N 60 1 → S 60 → (N 30 0 → False) → (S 28 → False) → False := fun an503 an601 as60 bn300 bs28 =>
    l243 an503 an601 as60 (fun t => h.nnn280 t bs28) bn300
  have l419 : N 50 3 → N 60 1 → (N 30 0 → False) → (S 28 → False) → False := fun an503 an601 bn300 bs28 =>
    h.nnn601 an601 (fun t => l353 an503 an601 t bn300 bs28)
  have l26 : S 50 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as50 bn252 bn272 bn342 bn352 bn502 =>
    h.lack502 as50 bn252 bn272 bn342 bn352 (fun t => l17 t) bn502
  have l135 : N 50 3 → N 60 1 → S 50 → S 60 → (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → False := fun an503 an601 as50 as60 bn252 bn272 bn342 bn352 =>
    l26 as50 bn252 bn272 bn342 bn352 (fun t => h.pair5060 as50 as60 an601 t an503)
  have l120 : N 34 2 → N 50 3 → N 60 1 → S 50 → S 60 → False := fun an342 an503 an601 as50 as60 =>
    h.f723450 an342 as50 (fun t => h.pair5060 as50 as60 an601 t an503)
  have l156 : N 50 3 → N 60 1 → S 50 → S 60 → (N 25 2 → False) → (N 27 2 → False) → (N 35 2 → False) → False := fun an503 an601 as50 as60 bn252 bn272 bn352 =>
    l135 an503 an601 as50 as60 bn252 bn272 (fun t => l120 t an503 an601 as50 as60) bn352
  have l122 : N 35 2 → N 50 3 → N 60 1 → S 50 → S 60 → False := fun an352 an503 an601 as50 as60 =>
    h.f723550 an352 as50 (fun t => h.pair5060 as50 as60 an601 t an503)
  have l169 : N 50 3 → N 60 1 → S 50 → S 60 → (N 25 2 → False) → (N 27 2 → False) → False := fun an503 an601 as50 as60 bn252 bn272 =>
    l156 an503 an601 as50 as60 bn252 bn272 (fun t => l122 t an503 an601 as50 as60)
  have l249 : N 30 0 → N 50 3 → N 60 1 → S 50 → S 60 → (N 27 2 → False) → False := fun an300 an503 an601 as50 as60 bn272 =>
    l169 an503 an601 as50 as60 (fun t => l184 t an300) bn272
  have l360 : N 30 0 → N 50 3 → N 60 1 → S 50 → S 60 → False := fun an300 an503 an601 as50 as60 =>
    l249 an300 an503 an601 as50 as60 (fun t => l185 t an300)
  have l421 : N 30 0 → N 50 3 → N 60 1 → S 50 → False := fun an300 an503 an601 as50 =>
    h.nnn601 an601 (fun t => l360 an300 an503 an601 as50 t)
  have l440 : N 50 3 → N 60 1 → S 50 → (S 28 → False) → False := fun an503 an601 as50 bs28 =>
    l419 an503 an601 (fun t => l421 t an503 an601 as50) bs28
  have l459 : N 50 3 → S 50 → (S 28 → False) → False := fun an503 as50 bs28 =>
    l446 an503 as50 (fun t => l440 an503 t as50 bs28) bs28
  have l75 : N 50 3 → S 28 → (N 25 1 → False) → (N 60 1 → False) → False := fun an503 as28 bn251 bn601 =>
    l20 as28 bn251 (fun t => h.f122850 t an503) bn601
  have l314 : N 50 3 → S 28 → (N 60 1 → False) → False := fun an503 as28 bn601 =>
    l75 an503 as28 (fun t => h.f122550 t an503) bn601
  have l248 : N 50 3 → N 60 1 → S 28 → S 50 → S 60 → (N 27 2 → False) → False := fun an503 an601 as28 as50 as60 bn272 =>
    l169 an503 an601 as50 as60 (fun t => h.f32528 t as28) bn272
  have l358 : N 50 3 → N 60 1 → S 28 → S 50 → S 60 → False := fun an503 an601 as28 as50 as60 =>
    l248 an503 an601 as28 as50 as60 (fun t => h.f32728 t as28)
  have l420 : N 50 3 → N 60 1 → S 28 → S 50 → False := fun an503 an601 as28 as50 =>
    h.nnn601 an601 (fun t => l358 an503 an601 as28 as50 t)
  have l458 : N 50 3 → S 28 → S 50 → False := fun an503 as28 as50 =>
    l314 an503 as28 (fun t => l420 an503 t as28 as50)
  have l463 : N 50 3 → S 50 → False := fun an503 as50 =>
    l459 an503 as50 (fun t => l458 an503 t as50)
  have l466 : S 50 → False := fun as50 =>
    l464 as50 (fun t => l463 t as50)
  exact l467 (fun t => l466 t)

theorem Rules.forcea (h : Rules S N U V) : (S 25 → False) → False := by
  intro hs25
  have l16 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn272 bn342 bn352 bn492 bn502 =>
    (Rules.forcec h) (fun t => h.lack492 t bn252 bn272 bn342 bn352 bn492 bn502)
  have l26 : N 25 2 → False := fun an252 =>
    h.nnn252 an252 hs25
  have l29 : (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn272 bn342 bn352 bn492 bn502 =>
    l16 (fun t => l26 t) bn272 bn342 bn352 bn492 bn502
  have l27 : N 25 5 → False := fun an255 =>
    h.nnn255 an255 hs25
  have l30 : S 27 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun as27 bn275 bn285 bn305 =>
    h.lack275 as27 (fun t => l27 t) bn275 bn285 bn305
  have l34 : N 27 2 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun an272 bn275 bn285 bn305 =>
    h.nnn272 an272 (fun t => l30 t bn275 bn285 bn305)
  have l40 : (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn275 bn285 bn305 bn342 bn352 bn492 bn502 =>
    l29 (fun t => l34 t bn275 bn285 bn305) bn342 bn352 bn492 bn502
  have l37 : N 27 5 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun an275 bn342 bn352 bn492 bn502 =>
    l29 (fun t => h.gain27 t an275) bn342 bn352 bn492 bn502
  have l76 : (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn285 bn305 bn342 bn352 bn492 bn502 =>
    l40 (fun t => l37 t bn342 bn352 bn492 bn502) bn285 bn305 bn342 bn352 bn492 bn502
  have l17 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn493 bn503 =>
    (Rules.forcec h) (fun t => h.lack493 t bn343 bn353 bn493 bn503)
  have l15 : (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False := fun bn251 bn281 bn491 bn601 =>
    (Rules.forcec h) (fun t => h.lack491 t bn251 bn281 bn491 bn601)
  have l25 : N 25 1 → False := fun an251 =>
    h.nnn251 an251 hs25
  have l28 : (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False := fun bn281 bn491 bn601 =>
    l15 (fun t => l25 t) bn281 bn491 bn601
  have l41 : N 49 2 → N 49 3 → (N 28 1 → False) → (N 60 1 → False) → False := fun an492 an493 bn281 bn601 =>
    l28 bn281 (fun t => h.gain49 t an492 an493) bn601
  have l49 : N 49 2 → (N 28 1 → False) → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → (N 60 1 → False) → False := fun an492 bn281 bn343 bn353 bn503 bn601 =>
    l17 bn343 bn353 (fun t => l41 an492 t bn281 bn601) bn503
  have l120 : (N 28 1 → False) → (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 34 3 → False) → (N 35 2 → False) → (N 35 3 → False) → (N 50 2 → False) → (N 50 3 → False) → (N 60 1 → False) → False := fun bn281 bn285 bn305 bn342 bn343 bn352 bn353 bn502 bn503 bn601 =>
    l76 bn285 bn305 bn342 bn352 (fun t => l49 t bn281 bn343 bn353 bn503 bn601) bn502
  have l188 : (N 28 1 → False) → (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 35 3 → False) → (N 50 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → False := fun bn281 bn285 bn305 bn342 bn352 bn353 bn502 bn503 bn601 bs34 =>
    l120 bn281 bn285 bn305 bn342 (fun t => h.nnn343 t bs34) bn352 bn353 bn502 bn503 bn601
  have l243 : (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 35 3 → False) → (N 50 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → False := fun bn285 bn305 bn342 bn352 bn353 bn502 bn503 bn601 bs28 bs34 =>
    l188 (fun t => h.nnn281 t bs28) bn285 bn305 bn342 bn352 bn353 bn502 bn503 bn601 bs34
  have l355 : (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 35 → False) → False := fun bn285 bn305 bn342 bn352 bn502 bn503 bn601 bs28 bs34 bs35 =>
    l243 bn285 bn305 bn342 bn352 (fun t => h.nnn353 t bs35) bn502 bn503 bn601 bs28 bs34
  have l406 : (N 28 5 → False) → (N 30 5 → False) → (N 35 2 → False) → (N 50 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 35 → False) → False := fun bn285 bn305 bn352 bn502 bn503 bn601 bs28 bs34 bs35 =>
    l355 bn285 bn305 (fun t => h.nnn342 t bs34) bn352 bn502 bn503 bn601 bs28 bs34 bs35
  have l23 : N 50 2 → (N 49 2 → False) → False := fun an502 bn492 =>
    (Rules.forcec h) (fun t => h.f725049 an502 t bn492)
  have l104 : N 50 2 → (N 28 1 → False) → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → (N 60 1 → False) → False := fun an502 bn281 bn343 bn353 bn503 bn601 =>
    l23 an502 (fun t => l49 t bn281 bn343 bn353 bn503 bn601)
  have l182 : N 50 2 → (N 28 1 → False) → (N 35 3 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → False := fun an502 bn281 bn353 bn503 bn601 bs34 =>
    l104 an502 bn281 (fun t => h.nnn343 t bs34) bn353 bn503 bn601
  have l228 : N 50 2 → (N 35 3 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → False := fun an502 bn353 bn503 bn601 bs28 bs34 =>
    l182 an502 (fun t => h.nnn281 t bs28) bn353 bn503 bn601 bs34
  have l346 : N 50 2 → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 35 → False) → False := fun an502 bn503 bn601 bs28 bs34 bs35 =>
    l228 an502 (fun t => h.nnn353 t bs35) bn503 bn601 bs28 bs34
  have l455 : (N 28 5 → False) → (N 30 5 → False) → (N 35 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 35 → False) → False := fun bn285 bn305 bn352 bn503 bn601 bs28 bs34 bs35 =>
    l406 bn285 bn305 bn352 (fun t => l346 t bn503 bn601 bs28 bs34 bs35) bn503 bn601 bs28 bs34 bs35
  have l47 : N 30 5 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun an305 bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => h.f43049 an305 t) bn503
  have l163 : N 30 5 → (N 35 3 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an305 bn353 bn503 bs34 =>
    l47 an305 (fun t => h.nnn343 t bs34) bn353 bn503
  have l315 : N 30 5 → (N 50 3 → False) → (S 34 → False) → (S 35 → False) → False := fun an305 bn503 bs34 bs35 =>
    l163 an305 (fun t => h.nnn353 t bs35) bn503 bs34
  have l495 : (N 28 5 → False) → (N 35 2 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 35 → False) → False := fun bn285 bn352 bn503 bn601 bs28 bs34 bs35 =>
    l455 bn285 (fun t => l315 t bn503 bs34 bs35) bn352 bn503 bn601 bs28 bs34 bs35
  have l569 : (N 28 5 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → (S 35 → False) → False := fun bn285 bn503 bn601 bs28 bs34 bs35 =>
    l495 bn285 (fun t => h.nnn352 t bs35) bn503 bn601 bs28 bs34 bs35
  have l31 : S 28 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun as28 bn275 bn285 bn305 =>
    h.lack285 as28 (fun t => l27 t) bn275 bn285 bn305
  have l45 : N 27 5 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun an275 bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => h.f42749 an275 t) bn503
  have l73 : S 28 → (N 28 5 → False) → (N 30 5 → False) → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun as28 bn285 bn305 bn343 bn353 bn503 =>
    l31 as28 (fun t => l45 t bn343 bn353 bn503) bn285 bn305
  have l172 : S 28 → (N 28 5 → False) → (N 30 5 → False) → (N 35 3 → False) → (N 50 3 → False) → (S 34 → False) → False := fun as28 bn285 bn305 bn353 bn503 bs34 =>
    l73 as28 bn285 bn305 (fun t => h.nnn343 t bs34) bn353 bn503
  have l326 : S 28 → (N 28 5 → False) → (N 30 5 → False) → (N 50 3 → False) → (S 34 → False) → (S 35 → False) → False := fun as28 bn285 bn305 bn503 bs34 bs35 =>
    l172 as28 bn285 bn305 (fun t => h.nnn353 t bs35) bn503 bs34
  have l475 : S 28 → (N 28 5 → False) → (N 50 3 → False) → (S 34 → False) → (S 35 → False) → False := fun as28 bn285 bn503 bs34 bs35 =>
    l326 as28 bn285 (fun t => h.f65 t as28 bn285) bn503 bs34 bs35
  have l624 : (N 28 5 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → (S 35 → False) → False := fun bn285 bn503 bn601 bs34 bs35 =>
    l569 bn285 bn503 bn601 (fun t => l475 t bn285 bn503 bs34 bs35) bs34 bs35
  have l46 : N 28 5 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun an285 bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => h.f42849 an285 t) bn503
  have l160 : N 28 5 → (N 35 3 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an285 bn353 bn503 bs34 =>
    l46 an285 (fun t => h.nnn343 t bs34) bn353 bn503
  have l311 : N 28 5 → (N 50 3 → False) → (S 34 → False) → (S 35 → False) → False := fun an285 bn503 bs34 bs35 =>
    l160 an285 (fun t => h.nnn353 t bs35) bn503 bs34
  have l651 : (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → (S 35 → False) → False := fun bn503 bn601 bs34 bs35 =>
    l624 (fun t => l311 t bn503 bs34 bs35) bn503 bn601 bs34 bs35
  have l11 : S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as50 bn280 bn300 bn500 bn600 =>
    h.lack500 as50 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l96 : S 50 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → (S 28 → False) → False := fun as50 bn300 bn500 bn600 bs28 =>
    l11 as50 (fun t => h.nnn280 t bs28) bn300 bn500 bn600
  have l18 : N 49 1 → N 50 0 → S 50 → False := fun an491 an500 as50 =>
    (Rules.forcec h) (fun t => h.pairC t as50 an500 an491)
  have l42 : N 50 0 → S 50 → (N 28 1 → False) → (N 60 1 → False) → False := fun an500 as50 bn281 bn601 =>
    l28 bn281 (fun t => l18 t an500 as50) bn601
  have l135 : S 50 → (N 28 1 → False) → (N 30 0 → False) → (N 60 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as50 bn281 bn300 bn600 bn601 bs28 =>
    l96 as50 bn300 (fun t => l42 t as50 bn281 bn601) bn600 bs28
  have l207 : S 50 → (N 30 0 → False) → (N 60 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as50 bn300 bn600 bn601 bs28 =>
    l135 as50 (fun t => h.nnn281 t bs28) bn300 bn600 bn601 bs28
  have l24 : N 60 0 → V → False := fun an600 av =>
    (Rules.forcec h) (fun t => h.f9 av t an600)
  have l33 : N 60 0 → (U → False) → False := fun an600 bu =>
    h.switch bu (fun t => l24 an600 t)
  have l36 : N 49 1 → N 60 0 → False := fun an491 an600 =>
    l33 an600 (fun t => h.f8t t an491 an600)
  have l44 : N 60 0 → (N 28 1 → False) → (N 60 1 → False) → False := fun an600 bn281 bn601 =>
    l28 bn281 (fun t => l36 t an600) bn601
  have l35 : N 28 1 → N 60 0 → False := fun an281 an600 =>
    l33 an600 (fun t => h.f828 t an281)
  have l193 : N 60 0 → (N 60 1 → False) → False := fun an600 bn601 =>
    l44 an600 (fun t => l35 t an600) bn601
  have l304 : S 50 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as50 bn300 bn601 bs28 =>
    l207 as50 bn300 (fun t => l193 t bn601) bn601 bs28
  have l506 : N 50 3 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun an503 bn300 bn601 bs28 =>
    h.nnn503 an503 (fun t => l304 t bn300 bn601 bs28)
  have l71 : N 50 3 → S 28 → (N 28 5 → False) → (N 30 5 → False) → False := fun an503 as28 bn285 bn305 =>
    l31 as28 (fun t => h.f42750 t an503) bn285 bn305
  have l463 : N 50 3 → S 28 → (N 28 5 → False) → False := fun an503 as28 bn285 =>
    l71 an503 as28 bn285 (fun t => h.f43050 t an503)
  have l602 : N 50 3 → (N 28 5 → False) → (N 30 0 → False) → (N 60 1 → False) → False := fun an503 bn285 bn300 bn601 =>
    l506 an503 bn300 bn601 (fun t => l463 an503 t bn285)
  have l3 : S 28 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as28 bn280 bn300 bn500 bn600 =>
    h.lack280 as28 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l20 : N 28 0 → N 28 5 → False := fun an280 an285 =>
    (Rules.forcec h) (fun t => h.f528 t an280 an285)
  have l93 : N 28 5 → S 28 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun an285 as28 bn300 bn500 bn600 =>
    l3 as28 (fun t => l20 t an285) bn300 bn500 bn600
  have l122 : N 28 5 → N 50 3 → S 28 → (N 30 0 → False) → (N 60 0 → False) → False := fun an285 an503 as28 bn300 bn600 =>
    l93 an285 as28 bn300 (fun t => h.f11 t an503) bn600
  have l62 : N 28 5 → N 60 0 → S 28 → False := fun an285 an600 as28 =>
    h.nnn600 an600 (fun t => h.pair2860 as28 t an285)
  have l252 : N 28 5 → N 50 3 → S 28 → (N 30 0 → False) → False := fun an285 an503 as28 bn300 =>
    l122 an285 an503 as28 bn300 (fun t => l62 an285 t as28)
  have l579 : N 28 5 → N 50 3 → (N 30 0 → False) → False := fun an285 an503 bn300 =>
    h.nnn285 an285 (fun t => l252 an285 an503 t bn300)
  have l642 : N 50 3 → (N 30 0 → False) → (N 60 1 → False) → False := fun an503 bn300 bn601 =>
    l602 an503 (fun t => l579 t an503 bn300) bn300 bn601
  have l32 : S 30 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun as30 bn275 bn285 bn305 =>
    h.lack305 as30 (fun t => l27 t) bn275 bn285 bn305
  have l56 : N 30 0 → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun an300 bn275 bn285 bn305 =>
    h.nnn300 an300 (fun t => l32 t bn275 bn285 bn305)
  have l79 : N 30 0 → N 50 3 → (N 28 5 → False) → (N 30 5 → False) → False := fun an300 an503 bn285 bn305 =>
    l56 an300 (fun t => h.f42750 t an503) bn285 bn305
  have l471 : N 30 0 → N 50 3 → (N 28 5 → False) → False := fun an300 an503 bn285 =>
    l79 an300 an503 bn285 (fun t => h.gain30 an300 t)
  have l92 : N 28 5 → N 30 0 → S 28 → False := fun an285 an300 as28 =>
    h.f60 an300 as28 (fun t => l20 t an285)
  have l577 : N 28 5 → N 30 0 → False := fun an285 an300 =>
    h.nnn285 an285 (fun t => l92 an285 an300 t)
  have l627 : N 30 0 → N 50 3 → False := fun an300 an503 =>
    l471 an300 an503 (fun t => l577 t an300)
  have l653 : N 50 3 → (N 60 1 → False) → False := fun an503 bn601 =>
    l642 an503 (fun t => l627 t an503) bn601
  have l662 : (N 60 1 → False) → (S 34 → False) → (S 35 → False) → False := fun bn601 bs34 bs35 =>
    l651 (fun t => l653 t bn601) bn601 bs34 bs35
  have l52 : S 35 → (N 35 4 → False) → (S 34 → False) → False := fun as35 bn354 bs34 =>
    h.lack354 as35 (fun t => h.nnn344 t bs34) bn354
  have l19 : N 35 4 → N 49 1 → S 35 → False := fun an354 an491 as35 =>
    (Rules.forcec h) (fun t => h.pairE as35 t an491 an354)
  have l43 : N 35 4 → S 35 → (N 28 1 → False) → (N 60 1 → False) → False := fun an354 as35 bn281 bn601 =>
    l28 bn281 (fun t => l19 an354 t as35) bn601
  have l88 : S 35 → (N 28 1 → False) → (N 60 1 → False) → (S 34 → False) → False := fun as35 bn281 bn601 bs34 =>
    l52 as35 (fun t => l43 t as35 bn281 bn601) bs34
  have l202 : S 35 → (N 60 1 → False) → (S 28 → False) → (S 34 → False) → False := fun as35 bn601 bs28 bs34 =>
    l88 as35 (fun t => h.nnn281 t bs28) bn601 bs34
  have l38 : S 28 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun as28 bn342 bn352 bn492 bn502 =>
    l29 (fun t => h.f32728 t as28) bn342 bn352 bn492 bn502
  have l106 : S 28 → S 35 → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as28 as35 bn342 bn352 bn502 =>
    l38 as28 bn342 bn352 (fun t => h.f724935 t as35 bn352) bn502
  have l370 : S 28 → S 35 → (N 35 2 → False) → (N 50 2 → False) → False := fun as28 as35 bn352 bn502 =>
    l106 as28 as35 (fun t => h.f723435 t as35 bn352) bn352 bn502
  have l415 : S 28 → S 35 → (N 35 2 → False) → False := fun as28 as35 bn352 =>
    l370 as28 as35 bn352 (fun t => h.f725035 t as35 bn352)
  have l86 : N 35 2 → N 35 3 → S 35 → (S 34 → False) → False := fun an352 an353 as35 bs34 =>
    l52 as35 (fun t => h.gain35 an352 an353 t) bs34
  have l327 : N 35 2 → S 28 → S 35 → (N 28 5 → False) → (N 30 5 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an352 as28 as35 bn285 bn305 bn503 bs34 =>
    l172 as28 bn285 bn305 (fun t => l86 an352 t as35 bs34) bn503 bs34
  have l477 : N 35 2 → S 28 → S 35 → (N 28 5 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an352 as28 as35 bn285 bn503 bs34 =>
    l327 an352 as28 as35 bn285 (fun t => h.f65 t as28 bn285) bn503 bs34
  have l554 : S 28 → S 35 → (N 28 5 → False) → (N 50 3 → False) → (S 34 → False) → False := fun as28 as35 bn285 bn503 bs34 =>
    l415 as28 as35 (fun t => l477 t as28 as35 bn285 bn503 bs34)
  have l594 : S 35 → (N 28 5 → False) → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → False := fun as35 bn285 bn503 bn601 bs34 =>
    l202 as35 bn601 (fun t => l554 t as35 bn285 bn503 bs34) bs34
  have l312 : N 28 5 → N 35 2 → S 35 → (N 50 3 → False) → (S 34 → False) → False := fun an285 an352 as35 bn503 bs34 =>
    l160 an285 (fun t => l86 an352 t as35 bs34) bn503 bs34
  have l551 : N 28 5 → S 28 → S 35 → (N 50 3 → False) → (S 34 → False) → False := fun an285 as28 as35 bn503 bs34 =>
    l415 as28 as35 (fun t => l312 an285 t as35 bn503 bs34)
  have l584 : N 28 5 → S 35 → (N 50 3 → False) → (S 34 → False) → False := fun an285 as35 bn503 bs34 =>
    h.nnn285 an285 (fun t => l551 an285 t as35 bn503 bs34)
  have l640 : S 35 → (N 50 3 → False) → (N 60 1 → False) → (S 34 → False) → False := fun as35 bn503 bn601 bs34 =>
    l594 as35 (fun t => l584 t as35 bn503 bs34) bn503 bn601 bs34
  have l661 : S 35 → (N 60 1 → False) → (S 34 → False) → False := fun as35 bn601 bs34 =>
    l640 as35 (fun t => l653 t bn601) bn601 bs34
  have l665 : (N 60 1 → False) → (S 34 → False) → False := fun bn601 bs34 =>
    l662 bn601 bs34 (fun t => l661 t bn601 bs34)
  have l48 : S 60 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun as60 bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => h.f10 t as60) bn503
  have l68 : N 60 1 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun an601 bn343 bn353 bn503 =>
    h.nnn601 an601 (fun t => l48 t bn343 bn353 bn503)
  have l169 : N 60 1 → (N 35 3 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an601 bn353 bn503 bs34 =>
    l68 an601 (fun t => h.nnn343 t bs34) bn353 bn503
  have l319 : N 60 1 → (N 50 3 → False) → (S 34 → False) → (S 35 → False) → False := fun an601 bn503 bs34 bs35 =>
    l169 an601 (fun t => h.nnn353 t bs35) bn503 bs34
  have l119 : S 50 → (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as50 bn285 bn305 bn342 bn352 bn502 =>
    l76 bn285 bn305 bn342 bn352 (fun t => h.f724950 t as50 bn502) bn502
  have l400 : S 50 → (N 28 5 → False) → (N 30 5 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as50 bn285 bn305 bn352 bn502 =>
    l119 as50 bn285 bn305 (fun t => h.f723450 t as50 bn502) bn352 bn502
  have l65 : N 50 2 → N 50 3 → N 60 1 → S 50 → False := fun an502 an503 an601 as50 =>
    h.nnn601 an601 (fun t => h.pair5060 as50 t an601 an502 an503)
  have l446 : N 50 3 → N 60 1 → S 50 → (N 28 5 → False) → (N 30 5 → False) → (N 35 2 → False) → False := fun an503 an601 as50 bn285 bn305 bn352 =>
    l400 as50 bn285 bn305 bn352 (fun t => l65 t an503 an601 as50)
  have l490 : N 50 3 → N 60 1 → S 50 → (N 28 5 → False) → (N 35 2 → False) → False := fun an503 an601 as50 bn285 bn352 =>
    l446 an503 an601 as50 bn285 (fun t => h.f43050 t an503) bn352
  have l510 : N 50 3 → N 60 1 → (N 28 5 → False) → (N 35 2 → False) → False := fun an503 an601 bn285 bn352 =>
    h.nnn503 an503 (fun t => l490 an503 an601 t bn285 bn352)
  have l408 : N 35 2 → N 50 3 → N 60 1 → S 50 → False := fun an352 an503 an601 as50 =>
    h.f723550 an352 as50 (fun t => l65 t an503 an601 as50)
  have l507 : N 35 2 → N 50 3 → N 60 1 → False := fun an352 an503 an601 =>
    h.nnn503 an503 (fun t => l408 an352 an503 an601 t)
  have l575 : N 50 3 → N 60 1 → (N 28 5 → False) → False := fun an503 an601 bn285 =>
    l510 an503 an601 bn285 (fun t => l507 t an503 an601)
  have l66 : N 28 5 → N 60 1 → S 28 → False := fun an285 an601 as28 =>
    h.nnn601 an601 (fun t => h.pair2860 as28 t an285)
  have l576 : N 28 5 → N 60 1 → False := fun an285 an601 =>
    h.nnn285 an285 (fun t => l66 an285 an601 t)
  have l634 : N 50 3 → N 60 1 → False := fun an503 an601 =>
    l575 an503 an601 (fun t => l576 t an601)
  have l659 : N 60 1 → (S 34 → False) → (S 35 → False) → False := fun an601 bs34 bs35 =>
    l319 an601 (fun t => l634 t an601) bs34 bs35
  have l118 : S 35 → (N 28 5 → False) → (N 30 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as35 bn285 bn305 bn342 bn352 bn502 =>
    l76 bn285 bn305 bn342 bn352 (fun t => h.f724935 t as35 bn352) bn502
  have l397 : S 35 → (N 28 5 → False) → (N 30 5 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as35 bn285 bn305 bn352 bn502 =>
    l118 as35 bn285 bn305 (fun t => h.f723435 t as35 bn352) bn352 bn502
  have l443 : S 35 → (N 28 5 → False) → (N 30 5 → False) → (N 35 2 → False) → False := fun as35 bn285 bn305 bn352 =>
    l397 as35 bn285 bn305 bn352 (fun t => h.f725035 t as35 bn352)
  have l39 : S 30 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun as30 bn342 bn352 bn492 bn502 =>
    l29 (fun t => h.f32730 t as30) bn342 bn352 bn492 bn502
  have l60 : N 30 5 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun an305 bn342 bn352 bn492 bn502 =>
    h.nnn305 an305 (fun t => l39 t bn342 bn352 bn492 bn502)
  have l114 : N 30 5 → S 35 → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun an305 as35 bn342 bn352 bn502 =>
    l60 an305 bn342 bn352 (fun t => h.f724935 t as35 bn352) bn502
  have l388 : N 30 5 → S 35 → (N 35 2 → False) → (N 50 2 → False) → False := fun an305 as35 bn352 bn502 =>
    l114 an305 as35 (fun t => h.f723435 t as35 bn352) bn352 bn502
  have l433 : N 30 5 → S 35 → (N 35 2 → False) → False := fun an305 as35 bn352 =>
    l388 an305 as35 bn352 (fun t => h.f725035 t as35 bn352)
  have l488 : S 35 → (N 28 5 → False) → (N 35 2 → False) → False := fun as35 bn285 bn352 =>
    l443 as35 bn285 (fun t => l433 t as35 bn352) bn352
  have l320 : N 35 2 → N 60 1 → S 35 → (N 50 3 → False) → (S 34 → False) → False := fun an352 an601 as35 bn503 bs34 =>
    l169 an601 (fun t => l86 an352 t as35 bs34) bn503 bs34
  have l566 : N 60 1 → S 35 → (N 28 5 → False) → (N 50 3 → False) → (S 34 → False) → False := fun an601 as35 bn285 bn503 bs34 =>
    l488 as35 bn285 (fun t => l320 t an601 as35 bn503 bs34)
  have l632 : N 60 1 → S 35 → (N 50 3 → False) → (S 34 → False) → False := fun an601 as35 bn503 bs34 =>
    l566 an601 as35 (fun t => l576 t an601) bn503 bs34
  have l660 : N 60 1 → S 35 → (S 34 → False) → False := fun an601 as35 bs34 =>
    l632 an601 as35 (fun t => l634 t an601) bs34
  have l664 : N 60 1 → (S 34 → False) → False := fun an601 bs34 =>
    l659 an601 bs34 (fun t => l660 an601 t bs34)
  have l667 : (S 34 → False) → False := fun bs34 =>
    l665 (fun t => l664 t bs34) bs34
  have l8 : S 34 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as34 bn280 bn300 bn500 bn600 =>
    h.lack340 as34 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l94 : S 34 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → (S 28 → False) → False := fun as34 bn300 bn500 bn600 bs28 =>
    l8 as34 (fun t => h.nnn280 t bs28) bn300 bn500 bn600
  have l126 : S 34 → (N 30 0 → False) → (N 60 0 → False) → (S 28 → False) → (S 50 → False) → False := fun as34 bn300 bn600 bs28 bs50 =>
    l94 as34 bn300 (fun t => h.nnn500 t bs50) bn600 bs28
  have l256 : S 34 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → (S 50 → False) → False := fun as34 bn300 bn601 bs28 bs50 =>
    l126 as34 bn300 (fun t => l193 t bn601) bs28 bs50
  have l526 : S 34 → (N 30 0 → False) → (N 60 1 → False) → (S 28 → False) → False := fun as34 bn300 bn601 bs28 =>
    l256 as34 bn300 bn601 bs28 (fun t => l304 t bn300 bn601 bs28)
  have l70 : S 28 → S 34 → (N 28 5 → False) → (N 30 5 → False) → False := fun as28 as34 bn285 bn305 =>
    l31 as28 (fun t => h.f2 t as34) bn285 bn305
  have l458 : S 28 → S 34 → (N 28 5 → False) → False := fun as28 as34 bn285 =>
    l70 as28 as34 bn285 (fun t => h.f65 t as28 bn285)
  have l606 : S 34 → (N 28 5 → False) → (N 30 0 → False) → (N 60 1 → False) → False := fun as34 bn285 bn300 bn601 =>
    l526 as34 bn300 bn601 (fun t => l458 t as34 bn285)
  have l95 : N 28 5 → S 34 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun an285 as34 bn300 bn500 bn600 =>
    l8 as34 (fun t => l20 t an285) bn300 bn500 bn600
  have l130 : N 28 5 → S 34 → (N 30 0 → False) → (N 60 0 → False) → (S 50 → False) → False := fun an285 as34 bn300 bn600 bs50 =>
    l95 an285 as34 bn300 (fun t => h.nnn500 t bs50) bn600
  have l265 : N 28 5 → S 34 → (N 30 0 → False) → (N 60 1 → False) → (S 50 → False) → False := fun an285 as34 bn300 bn601 bs50 =>
    l130 an285 as34 bn300 (fun t => l193 t bn601) bs50
  have l97 : N 28 5 → S 50 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun an285 as50 bn300 bn500 bn600 =>
    l11 as50 (fun t => l20 t an285) bn300 bn500 bn600
  have l138 : N 28 5 → S 50 → (N 28 1 → False) → (N 30 0 → False) → (N 60 0 → False) → (N 60 1 → False) → False := fun an285 as50 bn281 bn300 bn600 bn601 =>
    l97 an285 as50 bn300 (fun t => l42 t as50 bn281 bn601) bn600
  have l211 : N 28 5 → S 34 → S 50 → (N 30 0 → False) → (N 60 0 → False) → (N 60 1 → False) → False := fun an285 as34 as50 bn300 bn600 bn601 =>
    l138 an285 as50 (fun t => h.f122834 t as34) bn300 bn600 bn601
  have l307 : N 28 5 → S 34 → S 50 → (N 30 0 → False) → (N 60 1 → False) → False := fun an285 as34 as50 bn300 bn601 =>
    l211 an285 as34 as50 bn300 (fun t => l193 t bn601) bn601
  have l532 : N 28 5 → S 34 → (N 30 0 → False) → (N 60 1 → False) → False := fun an285 as34 bn300 bn601 =>
    l265 an285 as34 bn300 bn601 (fun t => l307 an285 as34 t bn300 bn601)
  have l646 : S 34 → (N 30 0 → False) → (N 60 1 → False) → False := fun as34 bn300 bn601 =>
    l606 as34 (fun t => l532 t as34 bn300 bn601) bn300 bn601
  have l78 : N 30 0 → S 34 → (N 28 5 → False) → (N 30 5 → False) → False := fun an300 as34 bn285 bn305 =>
    l56 an300 (fun t => h.f2 t as34) bn285 bn305
  have l466 : N 30 0 → S 34 → (N 28 5 → False) → False := fun an300 as34 bn285 =>
    l78 an300 as34 bn285 (fun t => h.gain30 an300 t)
  have l626 : N 30 0 → S 34 → False := fun an300 as34 =>
    l466 an300 as34 (fun t => l577 t an300)
  have l654 : S 34 → (N 60 1 → False) → False := fun as34 bn601 =>
    l646 as34 (fun t => l626 t as34) bn601
  have l14 : S 60 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as60 bn280 bn300 bn500 bn600 =>
    h.lack600 as60 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l67 : N 60 1 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun an601 bn280 bn300 bn500 bn600 =>
    h.nnn601 an601 (fun t => l14 t bn280 bn300 bn500 bn600)
  have l100 : N 60 1 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → (S 28 → False) → False := fun an601 bn300 bn500 bn600 bs28 =>
    l67 an601 (fun t => h.nnn280 t bs28) bn300 bn500 bn600
  have l150 : N 60 1 → (N 30 0 → False) → (N 60 0 → False) → (S 28 → False) → (S 50 → False) → False := fun an601 bn300 bn600 bs28 bs50 =>
    l100 an601 bn300 (fun t => h.nnn500 t bs50) bn600 bs28
  have l294 : N 60 1 → (N 30 0 → False) → (S 28 → False) → (S 50 → False) → False := fun an601 bn300 bs28 bs50 =>
    l150 an601 bn300 (fun t => h.gain60 t an601) bs28 bs50
  have l50 : S 34 → S 50 → (N 35 4 → False) → False := fun as34 as50 bn354 =>
    h.lack344 as34 (fun t => h.pair3450 as34 as50 t) bn354
  have l83 : S 34 → S 50 → (S 35 → False) → False := fun as34 as50 bs35 =>
    l50 as34 as50 (fun t => h.nnn354 t bs35)
  have l534 : N 60 1 → S 34 → (N 30 0 → False) → (S 28 → False) → (S 35 → False) → False := fun an601 as34 bn300 bs28 bs35 =>
    l294 an601 bn300 bs28 (fun t => l83 as34 t bs35)
  have l609 : N 60 1 → S 34 → (N 28 5 → False) → (N 30 0 → False) → (S 35 → False) → False := fun an601 as34 bn285 bn300 bs35 =>
    l534 an601 as34 bn300 (fun t => l458 t as34 bn285) bs35
  have l649 : N 60 1 → S 34 → (N 30 0 → False) → (S 35 → False) → False := fun an601 as34 bn300 bs35 =>
    l609 an601 as34 (fun t => l576 t an601) bn300 bs35
  have l655 : N 60 1 → S 34 → (S 35 → False) → False := fun an601 as34 bs35 =>
    l649 an601 as34 (fun t => l626 t as34) bs35
  have l84 : N 50 0 → S 34 → S 35 → S 50 → False := fun an500 as34 as35 as50 =>
    l50 as34 as50 (fun t => h.pair3550 as35 as50 an500 t)
  have l129 : S 34 → S 35 → S 50 → (N 30 0 → False) → (N 60 0 → False) → (S 28 → False) → False := fun as34 as35 as50 bn300 bn600 bs28 =>
    l94 as34 bn300 (fun t => l84 t as34 as35 as50) bn600 bs28
  have l259 : N 60 1 → S 34 → S 35 → S 50 → (N 30 0 → False) → (S 28 → False) → False := fun an601 as34 as35 as50 bn300 bs28 =>
    l129 as34 as35 as50 bn300 (fun t => h.gain60 t an601) bs28
  have l535 : N 60 1 → S 34 → S 35 → (N 30 0 → False) → (S 28 → False) → False := fun an601 as34 as35 bn300 bs28 =>
    l294 an601 bn300 bs28 (fun t => l259 an601 as34 as35 t bn300 bs28)
  have l613 : N 60 1 → S 34 → S 35 → (N 28 5 → False) → (N 30 0 → False) → False := fun an601 as34 as35 bn285 bn300 =>
    l535 an601 as34 as35 bn300 (fun t => l458 t as34 bn285)
  have l650 : N 60 1 → S 34 → S 35 → (N 30 0 → False) → False := fun an601 as34 as35 bn300 =>
    l613 an601 as34 as35 (fun t => l576 t an601) bn300
  have l657 : N 60 1 → S 34 → S 35 → False := fun an601 as34 as35 =>
    l650 an601 as34 as35 (fun t => l626 t as34)
  have l663 : N 60 1 → S 34 → False := fun an601 as34 =>
    l655 an601 as34 (fun t => l657 an601 as34 t)
  have l666 : S 34 → False := fun as34 =>
    l654 as34 (fun t => l663 t as34)
  exact l667 (fun t => l666 t)

theorem Rules.forced (h : Rules S N U V) : (S 34 → False) → (S 35 → False) → (S 50 → False) → False := by
  intro hs34 hs35 hs50
  have l23 : (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun bn255 bn275 bn285 bn305 =>
    (Rules.forcea h) (fun t => h.lack255 t bn255 bn275 bn285 bn305)
  have l17 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn493 bn503 =>
    (Rules.forcec h) (fun t => h.lack493 t bn343 bn353 bn493 bn503)
  have l26 : N 34 3 → False := fun an343 =>
    h.nnn343 an343 hs34
  have l35 : (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn353 bn493 bn503 =>
    l17 (fun t => l26 t) bn353 bn493 bn503
  have l29 : N 35 3 → False := fun an353 =>
    h.nnn353 an353 hs35
  have l37 : (N 49 3 → False) → (N 50 3 → False) → False := fun bn493 bn503 =>
    l35 (fun t => l29 t) bn493 bn503
  have l33 : N 50 3 → False := fun an503 =>
    h.nnn503 an503 hs50
  have l42 : (N 49 3 → False) → False := fun bn493 =>
    l37 bn493 (fun t => l33 t)
  have l44 : N 25 5 → False := fun an255 =>
    l42 (fun t => h.f42549 an255 t)
  have l49 : (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun bn275 bn285 bn305 =>
    l23 (fun t => l44 t) bn275 bn285 bn305
  have l45 : N 27 5 → False := fun an275 =>
    l42 (fun t => h.f42749 an275 t)
  have l50 : (N 28 5 → False) → (N 30 5 → False) → False := fun bn285 bn305 =>
    l49 (fun t => l45 t) bn285 bn305
  have l46 : N 28 5 → False := fun an285 =>
    l42 (fun t => h.f42849 an285 t)
  have l51 : (N 30 5 → False) → False := fun bn305 =>
    l50 (fun t => l46 t) bn305
  have l47 : N 30 5 → False := fun an305 =>
    l42 (fun t => h.f43049 an305 t)
  exact l51 (fun t => l47 t)

theorem Rules.forceb (h : Rules S N U V) : (S 28 → False) → (S 30 → False) → False := by
  intro hs28 hs30
  have l11 : S 50 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as50 bn280 bn300 bn500 bn600 =>
    h.lack500 as50 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l27 : N 28 0 → False := fun an280 =>
    h.nnn280 an280 hs28
  have l33 : S 50 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as50 bn300 bn500 bn600 =>
    l11 as50 (fun t => l27 t) bn300 bn500 bn600
  have l30 : N 30 0 → False := fun an300 =>
    h.nnn300 an300 hs30
  have l38 : S 50 → (N 50 0 → False) → (N 60 0 → False) → False := fun as50 bn500 bn600 =>
    l33 as50 (fun t => l30 t) bn500 bn600
  have l15 : (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False := fun bn251 bn281 bn491 bn601 =>
    (Rules.forcec h) (fun t => h.lack491 t bn251 bn281 bn491 bn601)
  have l28 : N 28 1 → False := fun an281 =>
    h.nnn281 an281 hs28
  have l35 : (N 25 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False := fun bn251 bn491 bn601 =>
    l15 bn251 (fun t => l28 t) bn491 bn601
  have l24 : N 60 0 → V → False := fun an600 av =>
    (Rules.forcec h) (fun t => h.f9 av t an600)
  have l42 : N 60 0 → (U → False) → False := fun an600 bu =>
    h.switch bu (fun t => l24 an600 t)
  have l49 : N 49 1 → N 60 0 → False := fun an491 an600 =>
    l42 an600 (fun t => h.f8t t an491 an600)
  have l53 : N 60 0 → (N 25 1 → False) → (N 60 1 → False) → False := fun an600 bn251 bn601 =>
    l35 bn251 (fun t => l49 t an600) bn601
  have l84 : S 50 → (N 25 1 → False) → (N 50 0 → False) → (N 60 1 → False) → False := fun as50 bn251 bn500 bn601 =>
    l38 as50 bn500 (fun t => l53 t bn251 bn601)
  have l14 : S 60 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as60 bn280 bn300 bn500 bn600 =>
    h.lack600 as60 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l34 : S 60 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as60 bn300 bn500 bn600 =>
    l14 as60 (fun t => l27 t) bn300 bn500 bn600
  have l39 : S 60 → (N 50 0 → False) → (N 60 0 → False) → False := fun as60 bn500 bn600 =>
    l34 as60 (fun t => l30 t) bn500 bn600
  have l76 : N 60 1 → (N 50 0 → False) → (N 60 0 → False) → False := fun an601 bn500 bn600 =>
    h.nnn601 an601 (fun t => l39 t bn500 bn600)
  have l85 : N 60 1 → (N 50 0 → False) → False := fun an601 bn500 =>
    l76 an601 bn500 (fun t => h.gain60 t an601)
  have l122 : S 50 → (N 25 1 → False) → (N 50 0 → False) → False := fun as50 bn251 bn500 =>
    l84 as50 bn251 bn500 (fun t => l85 t bn500)
  have l140 : (N 25 1 → False) → (N 50 0 → False) → (S 34 → False) → (S 35 → False) → False := fun bn251 bn500 bs34 bs35 =>
    (Rules.forced h) bs34 bs35 (fun t => l122 t bn251 bn500)
  have l17 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn493 bn503 =>
    (Rules.forcec h) (fun t => h.lack493 t bn343 bn353 bn493 bn503)
  have l25 : (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun bn255 bn275 bn285 bn305 =>
    (Rules.forcea h) (fun t => h.lack255 t bn255 bn275 bn285 bn305)
  have l29 : N 28 5 → False := fun an285 =>
    h.nnn285 an285 hs28
  have l36 : (N 25 5 → False) → (N 27 5 → False) → (N 30 5 → False) → False := fun bn255 bn275 bn305 =>
    l25 bn255 bn275 (fun t => l29 t) bn305
  have l31 : N 30 5 → False := fun an305 =>
    h.nnn305 an305 hs30
  have l40 : (N 25 5 → False) → (N 27 5 → False) → False := fun bn255 bn275 =>
    l36 bn255 bn275 (fun t => l31 t)
  have l43 : N 49 3 → (N 27 5 → False) → False := fun an493 bn275 =>
    l40 (fun t => h.f42549 t an493) bn275
  have l56 : (N 27 5 → False) → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun bn275 bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => l43 t bn275) bn503
  have l54 : N 27 5 → (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun an275 bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => h.f42749 an275 t) bn503
  have l69 : (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn503 =>
    l56 (fun t => l54 t bn343 bn353 bn503) bn343 bn353 bn503
  have l73 : N 25 1 → (N 34 3 → False) → (N 35 3 → False) → False := fun an251 bn343 bn353 =>
    l69 bn343 bn353 (fun t => h.f122550 an251 t)
  have l129 : N 25 1 → (N 35 3 → False) → (S 34 → False) → False := fun an251 bn353 bs34 =>
    l73 an251 (fun t => h.nnn343 t bs34) bn353
  have l134 : N 25 1 → (S 34 → False) → (S 35 → False) → False := fun an251 bs34 bs35 =>
    l129 an251 (fun t => h.nnn353 t bs35) bs34
  have l143 : (N 50 0 → False) → (S 34 → False) → (S 35 → False) → False := fun bn500 bs34 bs35 =>
    l140 (fun t => l134 t bs34 bs35) bn500 bs34 bs35
  have l60 : S 35 → (N 35 4 → False) → (S 34 → False) → False := fun as35 bn354 bs34 =>
    h.lack354 as35 (fun t => h.nnn344 t bs34) bn354
  have l19 : N 35 4 → N 49 1 → S 35 → False := fun an354 an491 as35 =>
    (Rules.forcec h) (fun t => h.pairE as35 t an491 an354)
  have l52 : N 35 4 → S 35 → (N 25 1 → False) → (N 60 1 → False) → False := fun an354 as35 bn251 bn601 =>
    l35 bn251 (fun t => l19 an354 t as35) bn601
  have l93 : S 35 → (N 25 1 → False) → (N 60 1 → False) → (S 34 → False) → False := fun as35 bn251 bn601 bs34 =>
    l60 as35 (fun t => l52 t as35 bn251 bn601) bs34
  have l124 : S 35 → (N 25 1 → False) → (N 50 0 → False) → (S 34 → False) → False := fun as35 bn251 bn500 bs34 =>
    l93 as35 bn251 (fun t => l85 t bn500) bs34
  have l16 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn272 bn342 bn352 bn492 bn502 =>
    (Rules.forcec h) (fun t => h.lack492 t bn252 bn272 bn342 bn352 bn492 bn502)
  have l41 : N 25 1 → N 25 5 → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun an251 an255 bn272 bn342 bn352 bn492 bn502 =>
    l16 (fun t => h.gain25 an251 t an255) bn272 bn342 bn352 bn492 bn502
  have l44 : N 25 1 → (N 27 2 → False) → (N 27 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun an251 bn272 bn275 bn342 bn352 bn492 bn502 =>
    l40 (fun t => l41 an251 t bn272 bn342 bn352 bn492 bn502) bn275
  have l45 : N 25 1 → (N 27 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → (S 27 → False) → False := fun an251 bn275 bn342 bn352 bn492 bn502 bs27 =>
    l44 an251 (fun t => h.nnn272 t bs27) bn275 bn342 bn352 bn492 bn502
  have l26 : N 25 1 → S 27 → False := fun an251 as27 =>
    (Rules.forcea h) (fun t => h.pairA t as27 an251)
  have l47 : N 25 1 → (N 27 5 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun an251 bn275 bn342 bn352 bn492 bn502 =>
    l45 an251 bn275 bn342 bn352 bn492 bn502 (fun t => l26 an251 t)
  have l46 : N 25 1 → N 27 5 → False := fun an251 an275 =>
    h.nnn275 an275 (fun t => l26 an251 t)
  have l65 : N 25 1 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun an251 bn342 bn352 bn492 bn502 =>
    l47 an251 (fun t => l46 an251 t) bn342 bn352 bn492 bn502
  have l98 : N 25 1 → S 35 → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun an251 as35 bn342 bn352 bn502 =>
    l65 an251 bn342 bn352 (fun t => h.f724935 t as35 bn352) bn502
  have l106 : N 25 1 → S 35 → (N 34 2 → False) → (N 35 2 → False) → False := fun an251 as35 bn342 bn352 =>
    l98 an251 as35 bn342 bn352 (fun t => h.f725035 t as35 bn352)
  have l115 : N 25 1 → S 35 → (N 35 2 → False) → False := fun an251 as35 bn352 =>
    l106 an251 as35 (fun t => h.f723435 t as35 bn352) bn352
  have l91 : N 35 2 → N 35 3 → S 35 → (S 34 → False) → False := fun an352 an353 as35 bs34 =>
    l60 as35 (fun t => h.gain35 an352 an353 t) bs34
  have l118 : N 25 1 → N 35 3 → S 35 → (S 34 → False) → False := fun an251 an353 as35 bs34 =>
    l115 an251 as35 (fun t => l91 t an353 as35 bs34)
  have l135 : N 25 1 → S 35 → (S 34 → False) → False := fun an251 as35 bs34 =>
    l129 an251 (fun t => l118 an251 t as35 bs34) bs34
  have l142 : S 35 → (N 50 0 → False) → (S 34 → False) → False := fun as35 bn500 bs34 =>
    l124 as35 (fun t => l135 t as35 bs34) bn500 bs34
  have l146 : (N 50 0 → False) → (S 34 → False) → False := fun bn500 bs34 =>
    l143 bn500 bs34 (fun t => l142 t bn500 bs34)
  have l72 : N 50 0 → (N 34 3 → False) → (N 35 3 → False) → False := fun an500 bn343 bn353 =>
    l69 bn343 bn353 (fun t => h.f11 an500 t)
  have l127 : N 50 0 → (N 35 3 → False) → (S 34 → False) → False := fun an500 bn353 bs34 =>
    l72 an500 (fun t => h.nnn343 t bs34) bn353
  have l132 : N 50 0 → (S 34 → False) → (S 35 → False) → False := fun an500 bs34 bs35 =>
    l127 an500 (fun t => h.nnn353 t bs35) bs34
  have l92 : N 50 0 → S 35 → S 50 → (S 34 → False) → False := fun an500 as35 as50 bs34 =>
    l60 as35 (fun t => h.pair3550 as35 as50 an500 t) bs34
  have l138 : N 50 0 → S 35 → (S 34 → False) → False := fun an500 as35 bs34 =>
    h.nnn500 an500 (fun t => l92 an500 as35 t bs34)
  have l144 : N 50 0 → (S 34 → False) → False := fun an500 bs34 =>
    l132 an500 bs34 (fun t => l138 an500 t bs34)
  have l148 : (S 34 → False) → False := fun bs34 =>
    l146 (fun t => l144 t bs34) bs34
  have l8 : S 34 → (N 28 0 → False) → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as34 bn280 bn300 bn500 bn600 =>
    h.lack340 as34 bn280 bn300 (fun t => h.f1 t) bn500 bn600
  have l32 : S 34 → (N 30 0 → False) → (N 50 0 → False) → (N 60 0 → False) → False := fun as34 bn300 bn500 bn600 =>
    l8 as34 (fun t => l27 t) bn300 bn500 bn600
  have l37 : S 34 → (N 50 0 → False) → (N 60 0 → False) → False := fun as34 bn500 bn600 =>
    l32 as34 (fun t => l30 t) bn500 bn600
  have l81 : S 34 → (N 25 1 → False) → (N 50 0 → False) → (N 60 1 → False) → False := fun as34 bn251 bn500 bn601 =>
    l37 as34 bn500 (fun t => l53 t bn251 bn601)
  have l121 : S 34 → (N 25 1 → False) → (N 50 0 → False) → False := fun as34 bn251 bn500 =>
    l81 as34 bn251 bn500 (fun t => l85 t bn500)
  have l141 : S 34 → (N 50 0 → False) → False := fun as34 bn500 =>
    l121 as34 (fun t => h.f122534 t as34) bn500
  have l58 : S 34 → S 50 → (N 35 4 → False) → False := fun as34 as50 bn354 =>
    h.lack344 as34 (fun t => h.pair3450 as34 as50 t) bn354
  have l88 : S 34 → S 50 → (S 35 → False) → False := fun as34 as50 bs35 =>
    l58 as34 as50 (fun t => h.nnn354 t bs35)
  have l136 : N 50 0 → S 34 → (S 35 → False) → False := fun an500 as34 bs35 =>
    h.nnn500 an500 (fun t => l88 as34 t bs35)
  have l89 : N 50 0 → S 34 → S 35 → S 50 → False := fun an500 as34 as35 as50 =>
    l58 as34 as50 (fun t => h.pair3550 as35 as50 an500 t)
  have l137 : N 50 0 → S 34 → S 35 → False := fun an500 as34 as35 =>
    h.nnn500 an500 (fun t => l89 an500 as34 as35 t)
  have l145 : N 50 0 → S 34 → False := fun an500 as34 =>
    l136 an500 as34 (fun t => l137 an500 as34 t)
  have l147 : S 34 → False := fun as34 =>
    l141 as34 (fun t => l145 t as34)
  exact l148 (fun t => l147 t)

theorem Rules.forcen272 (h : Rules S N U V) : N 27 2 → False := by
  intro hn272
  have l28 : S 28 → False := fun as28 =>
    (fun t => h.f32728 t as28) hn272
  have l35 : (S 30 → False) → False := fun bs30 =>
    (Rules.forceb h) (fun t => l28 t) bs30
  have l29 : S 30 → False := fun as30 =>
    (fun t => h.f32730 t as30) hn272
  exact l35 (fun t => l29 t)

theorem Rules.forcen275 (h : Rules S N U V) : N 27 5 → False := by
  intro hn275
  have l16 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn272 bn342 bn352 bn492 bn502 =>
    (Rules.forcec h) (fun t => h.lack492 t bn252 bn272 bn342 bn352 bn492 bn502)
  have l26 : (N 25 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn342 bn352 bn492 bn502 =>
    l16 bn252 (fun t => (Rules.forcen272 h) t) bn342 bn352 bn492 bn502
  have l28 : S 34 → False := fun as34 =>
    (fun t => h.f2 t as34) hn275
  have l32 : N 34 2 → False := fun an342 =>
    h.nnn342 an342 (fun t => l28 t)
  have l39 : (N 25 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn352 bn492 bn502 =>
    l26 bn252 (fun t => l32 t) bn352 bn492 bn502
  have l17 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn493 bn503 =>
    (Rules.forcec h) (fun t => h.lack493 t bn343 bn353 bn493 bn503)
  have l29 : N 49 3 → False := fun an493 =>
    (fun t => h.f42749 t an493) hn275
  have l36 : (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn503 =>
    l17 bn343 bn353 (fun t => l29 t) bn503
  have l30 : N 50 3 → False := fun an503 =>
    (fun t => h.f42750 t an503) hn275
  have l37 : (N 34 3 → False) → (N 35 3 → False) → False := fun bn343 bn353 =>
    l36 bn343 bn353 (fun t => l30 t)
  have l33 : N 34 3 → False := fun an343 =>
    h.nnn343 an343 (fun t => l28 t)
  have l40 : (N 35 3 → False) → False := fun bn353 =>
    l37 (fun t => l33 t) bn353
  have l43 : (S 35 → False) → False := fun bs35 =>
    l40 (fun t => h.nnn353 t bs35)
  have l34 : N 34 4 → False := fun an344 =>
    h.nnn344 an344 (fun t => l28 t)
  have l41 : S 35 → (N 35 4 → False) → False := fun as35 bn354 =>
    h.lack354 as35 (fun t => l34 t) bn354
  have l48 : (N 35 4 → False) → False := fun bn354 =>
    l43 (fun t => l41 t bn354)
  have l42 : N 35 2 → N 35 4 → False := fun an352 an354 =>
    l40 (fun t => h.gain35 an352 t an354)
  have l49 : N 35 2 → False := fun an352 =>
    l48 (fun t => l42 an352 t)
  have l52 : (N 25 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn492 bn502 =>
    l39 bn252 (fun t => l49 t) bn492 bn502
  have l45 : N 49 2 → (N 35 2 → False) → False := fun an492 bn352 =>
    l43 (fun t => h.f724935 an492 t bn352)
  have l53 : N 49 2 → False := fun an492 =>
    l45 an492 (fun t => l49 t)
  have l56 : (N 25 2 → False) → (N 50 2 → False) → False := fun bn252 bn502 =>
    l52 bn252 (fun t => l53 t) bn502
  have l46 : N 50 2 → (N 35 2 → False) → False := fun an502 bn352 =>
    l43 (fun t => h.f725035 an502 t bn352)
  have l54 : N 50 2 → False := fun an502 =>
    l46 an502 (fun t => l49 t)
  have l57 : (N 25 2 → False) → False := fun bn252 =>
    l56 bn252 (fun t => l54 t)
  have l58 : S 28 → False := fun as28 =>
    l57 (fun t => h.f32528 t as28)
  have l63 : (S 30 → False) → False := fun bs30 =>
    (Rules.forceb h) (fun t => l58 t) bs30
  have l59 : S 30 → False := fun as30 =>
    l57 (fun t => h.f32530 t as30)
  exact l63 (fun t => l59 t)

theorem Rules.forcen281 (h : Rules S N U V) : N 28 1 → False := by
  intro hn281
  have l15 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn272 bn342 bn352 bn492 bn502 =>
    (Rules.forcec h) (fun t => h.lack492 t bn252 bn272 bn342 bn352 bn492 bn502)
  have l26 : (N 25 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn342 bn352 bn492 bn502 =>
    l15 bn252 (fun t => (Rules.forcen272 h) t) bn342 bn352 bn492 bn502
  have l28 : (S 28 → False) → False := fun bs28 =>
    (fun t => h.nnn281 t bs28) hn281
  have l34 : N 25 2 → False := fun an252 =>
    l28 (fun t => h.f32528 an252 t)
  have l45 : (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn342 bn352 bn492 bn502 =>
    l26 (fun t => l34 t) bn342 bn352 bn492 bn502
  have l31 : S 34 → False := fun as34 =>
    (fun t => h.f122834 t as34) hn281
  have l40 : N 34 2 → False := fun an342 =>
    h.nnn342 an342 (fun t => l31 t)
  have l49 : (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn352 bn492 bn502 =>
    l45 (fun t => l40 t) bn352 bn492 bn502
  have l16 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn493 bn503 =>
    (Rules.forcec h) (fun t => h.lack493 t bn343 bn353 bn493 bn503)
  have l32 : N 50 3 → False := fun an503 =>
    (fun t => h.f122850 t an503) hn281
  have l44 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → False := fun bn343 bn353 bn493 =>
    l16 bn343 bn353 bn493 (fun t => l32 t)
  have l41 : N 34 3 → False := fun an343 =>
    h.nnn343 an343 (fun t => l31 t)
  have l50 : (N 35 3 → False) → (N 49 3 → False) → False := fun bn353 bn493 =>
    l44 (fun t => l41 t) bn353 bn493
  have l24 : (N 25 5 → False) → (N 27 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun bn255 bn275 bn285 bn305 =>
    (Rules.forcea h) (fun t => h.lack255 t bn255 bn275 bn285 bn305)
  have l27 : (N 25 5 → False) → (N 28 5 → False) → (N 30 5 → False) → False := fun bn255 bn285 bn305 =>
    l24 bn255 (fun t => (Rules.forcen275 h) t) bn285 bn305
  have l29 : S 28 → S 30 → False := fun as28 as30 =>
    (fun t => h.pairB as28 as30 t) hn281
  have l38 : S 30 → False := fun as30 =>
    l28 (fun t => l29 t as30)
  have l47 : N 30 5 → False := fun an305 =>
    h.nnn305 an305 (fun t => l38 t)
  have l53 : (N 25 5 → False) → (N 28 5 → False) → False := fun bn255 bn285 =>
    l27 bn255 bn285 (fun t => l47 t)
  have l55 : N 49 3 → (N 28 5 → False) → False := fun an493 bn285 =>
    l53 (fun t => h.f42549 t an493) bn285
  have l57 : N 49 3 → False := fun an493 =>
    l55 an493 (fun t => h.f42849 t an493)
  have l59 : (N 35 3 → False) → False := fun bn353 =>
    l50 bn353 (fun t => l57 t)
  have l61 : (S 35 → False) → False := fun bs35 =>
    l59 (fun t => h.nnn353 t bs35)
  have l42 : N 34 4 → False := fun an344 =>
    h.nnn344 an344 (fun t => l31 t)
  have l51 : S 35 → (N 35 4 → False) → False := fun as35 bn354 =>
    h.lack354 as35 (fun t => l42 t) bn354
  have l65 : (N 35 4 → False) → False := fun bn354 =>
    l61 (fun t => l51 t bn354)
  have l60 : N 35 2 → N 35 4 → False := fun an352 an354 =>
    l59 (fun t => h.gain35 an352 t an354)
  have l66 : N 35 2 → False := fun an352 =>
    l65 (fun t => l60 an352 t)
  have l68 : (N 49 2 → False) → (N 50 2 → False) → False := fun bn492 bn502 =>
    l49 (fun t => l66 t) bn492 bn502
  have l63 : N 49 2 → (N 35 2 → False) → False := fun an492 bn352 =>
    l61 (fun t => h.f724935 an492 t bn352)
  have l69 : N 49 2 → False := fun an492 =>
    l63 an492 (fun t => l66 t)
  have l71 : (N 50 2 → False) → False := fun bn502 =>
    l68 (fun t => l69 t) bn502
  have l64 : N 50 2 → (N 35 2 → False) → False := fun an502 bn352 =>
    l61 (fun t => h.f725035 an502 t bn352)
  have l70 : N 50 2 → False := fun an502 =>
    l64 an502 (fun t => l66 t)
  exact l71 (fun t => l70 t)

theorem Rules.forcen600 (h : Rules S N U V) : N 60 0 → False := by
  intro hn600
  have l15 : (N 25 1 → False) → (N 28 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False := fun bn251 bn281 bn491 bn601 =>
    (Rules.forcec h) (fun t => h.lack491 t bn251 bn281 bn491 bn601)
  have l29 : (N 25 1 → False) → (N 49 1 → False) → (N 60 1 → False) → False := fun bn251 bn491 bn601 =>
    l15 bn251 (fun t => (Rules.forcen281 h) t) bn491 bn601
  have l30 : N 60 1 → False := fun an601 =>
    (fun t => h.gain60 t an601) hn600
  have l34 : (N 25 1 → False) → (N 49 1 → False) → False := fun bn251 bn491 =>
    l29 bn251 bn491 (fun t => l30 t)
  have l24 : N 60 0 → V → False := fun an600 av =>
    (Rules.forcec h) (fun t => h.f9 av t an600)
  have l33 : V → False := fun av =>
    (fun t => l24 t av) hn600
  have l37 : (U → False) → False := fun bu =>
    h.switch bu (fun t => l33 t)
  have l39 : N 25 1 → False := fun an251 =>
    l37 (fun t => h.f825 t an251)
  have l41 : (N 49 1 → False) → False := fun bn491 =>
    l34 (fun t => l39 t) bn491
  have l32 : N 49 1 → U → False := fun an491 au =>
    (fun t => h.f8t au an491 t) hn600
  have l40 : N 49 1 → False := fun an491 =>
    l37 (fun t => l32 an491 t)
  exact l41 (fun t => l40 t)

theorem Rules.forcen601 (h : Rules S N U V) : N 60 1 → False := by
  intro hn601
  have l15 : (N 25 2 → False) → (N 27 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn272 bn342 bn352 bn492 bn502 =>
    (Rules.forcec h) (fun t => h.lack492 t bn252 bn272 bn342 bn352 bn492 bn502)
  have l25 : (N 25 2 → False) → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn252 bn342 bn352 bn492 bn502 =>
    l15 bn252 (fun t => (Rules.forcen272 h) t) bn342 bn352 bn492 bn502
  have l41 : S 28 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun as28 bn342 bn352 bn492 bn502 =>
    l25 (fun t => h.f32528 t as28) bn342 bn352 bn492 bn502
  have l45 : (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → (S 30 → False) → False := fun bn342 bn352 bn492 bn502 bs30 =>
    (Rules.forceb h) (fun t => l41 t bn342 bn352 bn492 bn502) bs30
  have l42 : S 30 → (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun as30 bn342 bn352 bn492 bn502 =>
    l25 (fun t => h.f32530 t as30) bn342 bn352 bn492 bn502
  have l46 : (N 34 2 → False) → (N 35 2 → False) → (N 49 2 → False) → (N 50 2 → False) → False := fun bn342 bn352 bn492 bn502 =>
    l45 bn342 bn352 bn492 bn502 (fun t => l42 t bn342 bn352 bn492 bn502)
  have l67 : S 34 → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as34 bn342 bn352 bn502 =>
    l46 bn342 bn352 (fun t => h.f724934 t as34 bn342) bn502
  have l50 : S 34 → (N 34 4 → False) → (S 35 → False) → False := fun as34 bn344 bs35 =>
    h.lack344 as34 bn344 (fun t => h.nnn354 t bs35)
  have l16 : (N 34 3 → False) → (N 35 3 → False) → (N 49 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn493 bn503 =>
    (Rules.forcec h) (fun t => h.lack493 t bn343 bn353 bn493 bn503)
  have l32 : (S 60 → False) → False := fun bs60 =>
    (fun t => h.nnn601 t bs60) hn601
  have l36 : N 49 3 → False := fun an493 =>
    l32 (fun t => h.f10 an493 t)
  have l40 : (N 34 3 → False) → (N 35 3 → False) → (N 50 3 → False) → False := fun bn343 bn353 bn503 =>
    l16 bn343 bn353 (fun t => l36 t) bn503
  have l47 : (N 34 3 → False) → (N 35 3 → False) → (S 50 → False) → False := fun bn343 bn353 bs50 =>
    l40 bn343 bn353 (fun t => h.nnn503 t bs50)
  have l34 : N 34 2 → N 34 3 → N 34 4 → S 34 → S 60 → False := fun an342 an343 an344 as34 as60 =>
    (fun t => h.pair3460 as34 as60 t an342 an343 an344) hn601
  have l39 : N 34 2 → N 34 3 → N 34 4 → S 34 → False := fun an342 an343 an344 as34 =>
    l32 (fun t => l34 an342 an343 an344 as34 t)
  have l55 : N 34 2 → N 34 4 → S 34 → (N 35 3 → False) → (S 50 → False) → False := fun an342 an344 as34 bn353 bs50 =>
    l47 (fun t => l39 an342 t an344 as34) bn353 bs50
  have l63 : N 34 2 → S 34 → (N 35 3 → False) → (S 35 → False) → (S 50 → False) → False := fun an342 as34 bn353 bs35 bs50 =>
    l50 as34 (fun t => l55 an342 t as34 bn353 bs50) bs35
  have l76 : N 34 2 → S 34 → (S 35 → False) → (S 50 → False) → False := fun an342 as34 bs35 bs50 =>
    l63 an342 as34 (fun t => h.nnn353 t bs35) bs35 bs50
  have l86 : S 34 → (N 35 2 → False) → (N 50 2 → False) → (S 35 → False) → (S 50 → False) → False := fun as34 bn352 bn502 bs35 bs50 =>
    l67 as34 (fun t => l76 t as34 bs35 bs50) bn352 bn502
  have l92 : (N 35 2 → False) → (N 50 2 → False) → (S 35 → False) → (S 50 → False) → False := fun bn352 bn502 bs35 bs50 =>
    (Rules.forced h) (fun t => l86 t bn352 bn502 bs35 bs50) bs35 bs50
  have l68 : S 35 → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as35 bn342 bn352 bn502 =>
    l46 bn342 bn352 (fun t => h.f724935 t as35 bn352) bn502
  have l88 : S 35 → (N 35 2 → False) → (N 50 2 → False) → False := fun as35 bn352 bn502 =>
    l68 as35 (fun t => h.f723435 t as35 bn352) bn352 bn502
  have l98 : (N 35 2 → False) → (N 50 2 → False) → (S 50 → False) → False := fun bn352 bn502 bs50 =>
    l92 bn352 bn502 (fun t => l88 t bn352 bn502) bs50
  have l53 : (N 35 3 → False) → (S 34 → False) → (S 50 → False) → False := fun bn353 bs34 bs50 =>
    l47 (fun t => h.nnn343 t bs34) bn353 bs50
  have l51 : N 35 2 → N 35 3 → S 35 → (N 34 4 → False) → False := fun an352 an353 as35 bn344 =>
    h.lack354 as35 bn344 (fun t => h.gain35 an352 an353 t)
  have l64 : N 35 2 → N 35 3 → S 35 → (S 34 → False) → False := fun an352 an353 as35 bs34 =>
    l51 an352 an353 as35 (fun t => h.nnn344 t bs34)
  have l70 : N 35 2 → S 35 → (S 34 → False) → (S 50 → False) → False := fun an352 as35 bs34 bs50 =>
    l53 (fun t => l64 an352 t as35 bs34) bs34 bs50
  have l54 : S 35 → (N 35 3 → False) → (S 50 → False) → False := fun as35 bn353 bs50 =>
    l47 (fun t => h.f733435 t as35 bn353) bn353 bs50
  have l49 : N 35 2 → N 35 3 → S 34 → (N 34 4 → False) → False := fun an352 an353 as34 bn344 =>
    h.lack344 as34 bn344 (fun t => h.gain35 an352 an353 t)
  have l52 : N 34 2 → N 34 4 → N 35 3 → S 34 → False := fun an342 an344 an353 as34 =>
    h.f733534 an353 as34 (fun t => l39 an342 t an344 as34)
  have l60 : N 34 2 → N 35 2 → N 35 3 → S 34 → False := fun an342 an352 an353 as34 =>
    l49 an352 an353 as34 (fun t => l52 an342 t an353 as34)
  have l71 : N 34 2 → N 35 2 → S 34 → S 35 → (S 50 → False) → False := fun an342 an352 as34 as35 bs50 =>
    l54 as35 (fun t => l60 an342 an352 t as34) bs50
  have l79 : N 35 2 → S 34 → S 35 → (S 50 → False) → False := fun an352 as34 as35 bs50 =>
    h.f723534 an352 as34 (fun t => l71 t an352 as34 as35 bs50)
  have l93 : N 35 2 → S 35 → (S 50 → False) → False := fun an352 as35 bs50 =>
    l70 an352 as35 (fun t => l79 an352 t as35 bs50) bs50
  have l96 : N 35 2 → (S 50 → False) → False := fun an352 bs50 =>
    h.nnn352 an352 (fun t => l93 an352 t bs50)
  have l101 : (N 50 2 → False) → (S 50 → False) → False := fun bn502 bs50 =>
    l98 (fun t => l96 t bs50) bn502 bs50
  have l104 : (S 50 → False) → False := fun bs50 =>
    l101 (fun t => h.nnn502 t bs50) bs50
  have l69 : S 50 → (N 34 2 → False) → (N 35 2 → False) → (N 50 2 → False) → False := fun as50 bn342 bn352 bn502 =>
    l46 bn342 bn352 (fun t => h.f724950 t as50 bn502) bn502
  have l91 : S 50 → (N 35 2 → False) → (N 50 2 → False) → False := fun as50 bn352 bn502 =>
    l69 as50 (fun t => h.f723450 t as50 bn502) bn352 bn502
  have l100 : S 50 → (N 50 2 → False) → False := fun as50 bn502 =>
    l91 as50 (fun t => h.f723550 t as50 bn502) bn502
  have l33 : N 50 2 → N 50 3 → S 50 → S 60 → False := fun an502 an503 as50 as60 =>
    (fun t => h.pair5060 as50 as60 t an502 an503) hn601
  have l38 : N 50 2 → N 50 3 → S 50 → False := fun an502 an503 as50 =>
    l32 (fun t => l33 an502 an503 as50 t)
  have l48 : N 50 2 → S 50 → (N 34 3 → False) → (N 35 3 → False) → False := fun an502 as50 bn343 bn353 =>
    l40 bn343 bn353 (fun t => l38 an502 t as50)
  have l56 : N 50 2 → S 50 → (N 35 3 → False) → (S 34 → False) → False := fun an502 as50 bn353 bs34 =>
    l48 an502 as50 (fun t => h.nnn343 t bs34) bn353
  have l72 : N 50 2 → S 50 → (S 34 → False) → (S 35 → False) → False := fun an502 as50 bs34 bs35 =>
    l56 an502 as50 (fun t => h.nnn353 t bs35) bs34
  have l61 : S 34 → S 50 → (S 35 → False) → False := fun as34 as50 bs35 =>
    l50 as34 (fun t => h.pair3450 as34 as50 t) bs35
  have l94 : N 50 2 → S 50 → (S 35 → False) → False := fun an502 as50 bs35 =>
    l72 an502 as50 (fun t => l61 t as50 bs35) bs35
  have l99 : N 50 2 → S 50 → (N 35 2 → False) → False := fun an502 as50 bn352 =>
    l94 an502 as50 (fun t => h.f725035 an502 t bn352)
  have l73 : N 35 2 → N 50 2 → S 35 → S 50 → (S 34 → False) → False := fun an352 an502 as35 as50 bs34 =>
    l56 an502 as50 (fun t => l64 an352 t as35 bs34) bs34
  have l57 : N 50 2 → S 35 → S 50 → (N 35 3 → False) → False := fun an502 as35 as50 bn353 =>
    l48 an502 as50 (fun t => h.f733435 t as35 bn353) bn353
  have l59 : N 35 2 → N 35 3 → S 34 → S 50 → False := fun an352 an353 as34 as50 =>
    l49 an352 an353 as34 (fun t => h.pair3450 as34 as50 t)
  have l74 : N 35 2 → N 50 2 → S 34 → S 35 → S 50 → False := fun an352 an502 as34 as35 as50 =>
    l57 an502 as35 as50 (fun t => l59 an352 t as34 as50)
  have l95 : N 35 2 → N 50 2 → S 35 → S 50 → False := fun an352 an502 as35 as50 =>
    l73 an352 an502 as35 as50 (fun t => l74 an352 an502 t as35 as50)
  have l97 : N 35 2 → N 50 2 → S 50 → False := fun an352 an502 as50 =>
    h.nnn352 an352 (fun t => l95 an352 an502 t as50)
  have l102 : N 50 2 → S 50 → False := fun an502 as50 =>
    l99 an502 as50 (fun t => l97 t an502 as50)
  have l103 : S 50 → False := fun as50 =>
    l100 as50 (fun t => l102 t as50)
  exact l104 (fun t => l103 t)

open Lean Elab Command in
run_cmd do
  for decl in #[``Rules.forcec, ``Rules.forcea, ``Rules.forced, ``Rules.forceb, ``Rules.forcen272, ``Rules.forcen275, ``Rules.forcen281, ``Rules.forcen600, ``Rules.forcen601] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
