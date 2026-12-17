import Maths.SixSpeciesClassification.Hybrid.NestedCaps
import Maths.SixSpeciesClassification.Hybrid.NestedCompare
import Maths.SixSpeciesClassification.Hybrid.NestedLogic

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop} {y z : Pop}

def Loss (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) (m i : ℕ) :=
  0 < w m ∧ row p (x m) ⟨i % 6, Nat.mod_lt _ (by decide)⟩ ≤ 0

theorem no_gain (h : Table p w x) (m : ℕ) (a : 0 < w m)
    (r0 : g0 p (x m) ≤ 0) (r1 : g1 p (x m) ≤ 0) (r2 : g2 p (x m) ≤ 0)
    (r3 : g3 p (x m) ≤ 0) (r4 : g4 p (x m) ≤ 0) (r5 : g5 p (x m) ≤ 0) : False := by
  obtain ⟨i,hi⟩ := h.gain m a
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (not_lt_of_ge r0) hi
  · exact (not_lt_of_ge r1) hi
  · exact (not_lt_of_ge r2) hi
  · exact (not_lt_of_ge r3) hi
  · exact (not_lt_of_ge r4) hi
  · exact (not_lt_of_ge r5) hi

theorem zero_rate {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < a → r = 0) : a*r = 0 := by
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul]
  · rw [hr e,mul_zero]

theorem gain_nonneg {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < a → 0 < r) : 0 ≤ a*r := by
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul]
  · exact (mul_pos e (hr e)).le

theorem lack0 (h : Table p w x)
    (q28 : Loss p w x 28 0 → False)
    (q30 : Loss p w x 30 0 → False)
    (q34 : Loss p w x 34 0 → False)
    (q50 : Loss p w x 50 0 → False)
    (q60 : Loss p w x 60 0 → False)
    (m : ℕ) (hm : m = 28 ∨ m = 30 ∨ m = 34 ∨ m = 50 ∨ m = 60) (pos : 0 < w m) : False := by
  have e : w 25 * g0 p (x 25) + w 27 * g0 p (x 27) + w 28 * g0 p (x 28) + w 30 * g0 p (x 30) + w 34 * g0 p (x 34) + w 35 * g0 p (x 35) + w 49 * g0 p (x 49) + w 50 * g0 p (x 50) + w 60 * g0 p (x 60) ≤ 0 := h.mean 0
  have z25 := zero_rate (h.nn 25) (fun a => (h.f25 a).r0)
  have z27 := zero_rate (h.nn 27) (fun a => (h.f27 a).r0)
  have f28 (a : 0 < w 28) : 0 < g0 p (x 28) :=
    lt_of_not_ge fun k => q28 ⟨a,k⟩
  have z28 := gain_nonneg (h.nn 28) f28
  have f30 (a : 0 < w 30) : 0 < g0 p (x 30) :=
    lt_of_not_ge fun k => q30 ⟨a,k⟩
  have z30 := gain_nonneg (h.nn 30) f30
  have f34 (a : 0 < w 34) : 0 < g0 p (x 34) :=
    lt_of_not_ge fun k => q34 ⟨a,k⟩
  have z34 := gain_nonneg (h.nn 34) f34
  have z35 := zero_rate (h.nn 35) (fun a => (h.f35 a).r0)
  have z49 := zero_rate (h.nn 49) (fun a => (h.f49 a).r0)
  have f50 (a : 0 < w 50) : 0 < g0 p (x 50) :=
    lt_of_not_ge fun k => q50 ⟨a,k⟩
  have z50 := gain_nonneg (h.nn 50) f50
  have f60 (a : 0 < w 60) : 0 < g0 p (x 60) :=
    lt_of_not_ge fun k => q60 ⟨a,k⟩
  have z60 := gain_nonneg (h.nn 60) f60
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · linarith only [e,mul_pos pos (f28 pos),z25,z27,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f30 pos),z25,z27,z28,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f34 pos),z25,z27,z28,z30,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f50 pos),z25,z27,z28,z30,z34,z35,z49,z60]
  · linarith only [e,mul_pos pos (f60 pos),z25,z27,z28,z30,z34,z35,z49,z50]

theorem lack1 (h : Table p w x)
    (q25 : Loss p w x 25 1 → False)
    (q28 : Loss p w x 28 1 → False)
    (q49 : Loss p w x 49 1 → False)
    (q60 : Loss p w x 60 1 → False)
    (m : ℕ) (hm : m = 25 ∨ m = 28 ∨ m = 49 ∨ m = 60) (pos : 0 < w m) : False := by
  have e : w 25 * g1 p (x 25) + w 27 * g1 p (x 27) + w 28 * g1 p (x 28) + w 30 * g1 p (x 30) + w 34 * g1 p (x 34) + w 35 * g1 p (x 35) + w 49 * g1 p (x 49) + w 50 * g1 p (x 50) + w 60 * g1 p (x 60) ≤ 0 := h.mean 1
  have f25 (a : 0 < w 25) : 0 < g1 p (x 25) :=
    lt_of_not_ge fun k => q25 ⟨a,k⟩
  have z25 := gain_nonneg (h.nn 25) f25
  have z27 := zero_rate (h.nn 27) (fun a => (h.f27 a).r1)
  have f28 (a : 0 < w 28) : 0 < g1 p (x 28) :=
    lt_of_not_ge fun k => q28 ⟨a,k⟩
  have z28 := gain_nonneg (h.nn 28) f28
  have z30 := zero_rate (h.nn 30) (fun a => (h.f30 a).r1)
  have z34 := zero_rate (h.nn 34) (fun a => (h.f34 a).r1)
  have z35 := zero_rate (h.nn 35) (fun a => (h.f35 a).r1)
  have f49 (a : 0 < w 49) : 0 < g1 p (x 49) :=
    lt_of_not_ge fun k => q49 ⟨a,k⟩
  have z49 := gain_nonneg (h.nn 49) f49
  have z50 := zero_rate (h.nn 50) (fun a => (h.f50 a).r1)
  have f60 (a : 0 < w 60) : 0 < g1 p (x 60) :=
    lt_of_not_ge fun k => q60 ⟨a,k⟩
  have z60 := gain_nonneg (h.nn 60) f60
  rcases hm with rfl|rfl|rfl|rfl
  · linarith only [e,mul_pos pos (f25 pos),z27,z28,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f28 pos),z25,z27,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f49 pos),z25,z27,z28,z30,z34,z35,z50,z60]
  · linarith only [e,mul_pos pos (f60 pos),z25,z27,z28,z30,z34,z35,z49,z50]

theorem lack2 (h : Table p w x)
    (q25 : Loss p w x 25 2 → False)
    (q27 : Loss p w x 27 2 → False)
    (q34 : Loss p w x 34 2 → False)
    (q35 : Loss p w x 35 2 → False)
    (q49 : Loss p w x 49 2 → False)
    (q50 : Loss p w x 50 2 → False)
    (m : ℕ) (hm : m = 25 ∨ m = 27 ∨ m = 34 ∨ m = 35 ∨ m = 49 ∨ m = 50) (pos : 0 < w m) : False := by
  have e : w 25 * g2 p (x 25) + w 27 * g2 p (x 27) + w 28 * g2 p (x 28) + w 30 * g2 p (x 30) + w 34 * g2 p (x 34) + w 35 * g2 p (x 35) + w 49 * g2 p (x 49) + w 50 * g2 p (x 50) + w 60 * g2 p (x 60) ≤ 0 := h.mean 2
  have f25 (a : 0 < w 25) : 0 < g2 p (x 25) :=
    lt_of_not_ge fun k => q25 ⟨a,k⟩
  have z25 := gain_nonneg (h.nn 25) f25
  have f27 (a : 0 < w 27) : 0 < g2 p (x 27) :=
    lt_of_not_ge fun k => q27 ⟨a,k⟩
  have z27 := gain_nonneg (h.nn 27) f27
  have z28 := zero_rate (h.nn 28) (fun a => (h.f28 a).r2)
  have z30 := zero_rate (h.nn 30) (fun a => (h.f30 a).r2)
  have f34 (a : 0 < w 34) : 0 < g2 p (x 34) :=
    lt_of_not_ge fun k => q34 ⟨a,k⟩
  have z34 := gain_nonneg (h.nn 34) f34
  have f35 (a : 0 < w 35) : 0 < g2 p (x 35) :=
    lt_of_not_ge fun k => q35 ⟨a,k⟩
  have z35 := gain_nonneg (h.nn 35) f35
  have f49 (a : 0 < w 49) : 0 < g2 p (x 49) :=
    lt_of_not_ge fun k => q49 ⟨a,k⟩
  have z49 := gain_nonneg (h.nn 49) f49
  have f50 (a : 0 < w 50) : 0 < g2 p (x 50) :=
    lt_of_not_ge fun k => q50 ⟨a,k⟩
  have z50 := gain_nonneg (h.nn 50) f50
  have z60 := zero_rate (h.nn 60) (fun a => (h.f60 a).r2)
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · linarith only [e,mul_pos pos (f25 pos),z27,z28,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f27 pos),z25,z28,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f34 pos),z25,z27,z28,z30,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f35 pos),z25,z27,z28,z30,z34,z49,z50,z60]
  · linarith only [e,mul_pos pos (f49 pos),z25,z27,z28,z30,z34,z35,z50,z60]
  · linarith only [e,mul_pos pos (f50 pos),z25,z27,z28,z30,z34,z35,z49,z60]

theorem lack3 (h : Table p w x)
    (q34 : Loss p w x 34 3 → False)
    (q35 : Loss p w x 35 3 → False)
    (q49 : Loss p w x 49 3 → False)
    (q50 : Loss p w x 50 3 → False)
    (m : ℕ) (hm : m = 34 ∨ m = 35 ∨ m = 49 ∨ m = 50) (pos : 0 < w m) : False := by
  have e : w 25 * g3 p (x 25) + w 27 * g3 p (x 27) + w 28 * g3 p (x 28) + w 30 * g3 p (x 30) + w 34 * g3 p (x 34) + w 35 * g3 p (x 35) + w 49 * g3 p (x 49) + w 50 * g3 p (x 50) + w 60 * g3 p (x 60) ≤ 0 := h.mean 3
  have z25 := zero_rate (h.nn 25) (fun a => (h.f25 a).r3)
  have z27 := zero_rate (h.nn 27) (fun a => (h.f27 a).r3)
  have z28 := zero_rate (h.nn 28) (fun a => (h.f28 a).r3)
  have z30 := zero_rate (h.nn 30) (fun a => (h.f30 a).r3)
  have f34 (a : 0 < w 34) : 0 < g3 p (x 34) :=
    lt_of_not_ge fun k => q34 ⟨a,k⟩
  have z34 := gain_nonneg (h.nn 34) f34
  have f35 (a : 0 < w 35) : 0 < g3 p (x 35) :=
    lt_of_not_ge fun k => q35 ⟨a,k⟩
  have z35 := gain_nonneg (h.nn 35) f35
  have f49 (a : 0 < w 49) : 0 < g3 p (x 49) :=
    lt_of_not_ge fun k => q49 ⟨a,k⟩
  have z49 := gain_nonneg (h.nn 49) f49
  have f50 (a : 0 < w 50) : 0 < g3 p (x 50) :=
    lt_of_not_ge fun k => q50 ⟨a,k⟩
  have z50 := gain_nonneg (h.nn 50) f50
  have z60 := zero_rate (h.nn 60) (fun a => (h.f60 a).r3)
  rcases hm with rfl|rfl|rfl|rfl
  · linarith only [e,mul_pos pos (f34 pos),z25,z27,z28,z30,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f35 pos),z25,z27,z28,z30,z34,z49,z50,z60]
  · linarith only [e,mul_pos pos (f49 pos),z25,z27,z28,z30,z34,z35,z50,z60]
  · linarith only [e,mul_pos pos (f50 pos),z25,z27,z28,z30,z34,z35,z49,z60]

theorem lack4 (h : Table p w x)
    (q34 : Loss p w x 34 4 → False)
    (q35 : Loss p w x 35 4 → False)
    (m : ℕ) (hm : m = 34 ∨ m = 35) (pos : 0 < w m) : False := by
  have e : w 25 * g4 p (x 25) + w 27 * g4 p (x 27) + w 28 * g4 p (x 28) + w 30 * g4 p (x 30) + w 34 * g4 p (x 34) + w 35 * g4 p (x 35) + w 49 * g4 p (x 49) + w 50 * g4 p (x 50) + w 60 * g4 p (x 60) ≤ 0 := h.mean 4
  have z25 := zero_rate (h.nn 25) (fun a => (h.f25 a).r4)
  have z27 := zero_rate (h.nn 27) (fun a => (h.f27 a).r4)
  have z28 := zero_rate (h.nn 28) (fun a => (h.f28 a).r4)
  have z30 := zero_rate (h.nn 30) (fun a => (h.f30 a).r4)
  have f34 (a : 0 < w 34) : 0 < g4 p (x 34) :=
    lt_of_not_ge fun k => q34 ⟨a,k⟩
  have z34 := gain_nonneg (h.nn 34) f34
  have f35 (a : 0 < w 35) : 0 < g4 p (x 35) :=
    lt_of_not_ge fun k => q35 ⟨a,k⟩
  have z35 := gain_nonneg (h.nn 35) f35
  have z49 := zero_rate (h.nn 49) (fun a => (h.f49 a).r4)
  have z50 := zero_rate (h.nn 50) (fun a => (h.f50 a).r4)
  have z60 := zero_rate (h.nn 60) (fun a => (h.f60 a).r4)
  rcases hm with rfl|rfl
  · linarith only [e,mul_pos pos (f34 pos),z25,z27,z28,z30,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f35 pos),z25,z27,z28,z30,z34,z49,z50,z60]

theorem lack5 (h : Table p w x)
    (q25 : Loss p w x 25 5 → False)
    (q27 : Loss p w x 27 5 → False)
    (q28 : Loss p w x 28 5 → False)
    (q30 : Loss p w x 30 5 → False)
    (m : ℕ) (hm : m = 25 ∨ m = 27 ∨ m = 28 ∨ m = 30) (pos : 0 < w m) : False := by
  have e : w 25 * g5 p (x 25) + w 27 * g5 p (x 27) + w 28 * g5 p (x 28) + w 30 * g5 p (x 30) + w 34 * g5 p (x 34) + w 35 * g5 p (x 35) + w 49 * g5 p (x 49) + w 50 * g5 p (x 50) + w 60 * g5 p (x 60) ≤ 0 := h.mean 5
  have f25 (a : 0 < w 25) : 0 < g5 p (x 25) :=
    lt_of_not_ge fun k => q25 ⟨a,k⟩
  have z25 := gain_nonneg (h.nn 25) f25
  have f27 (a : 0 < w 27) : 0 < g5 p (x 27) :=
    lt_of_not_ge fun k => q27 ⟨a,k⟩
  have z27 := gain_nonneg (h.nn 27) f27
  have f28 (a : 0 < w 28) : 0 < g5 p (x 28) :=
    lt_of_not_ge fun k => q28 ⟨a,k⟩
  have z28 := gain_nonneg (h.nn 28) f28
  have f30 (a : 0 < w 30) : 0 < g5 p (x 30) :=
    lt_of_not_ge fun k => q30 ⟨a,k⟩
  have z30 := gain_nonneg (h.nn 30) f30
  have z34 := zero_rate (h.nn 34) (fun a => (h.f34 a).r5)
  have z35 := zero_rate (h.nn 35) (fun a => (h.f35 a).r5)
  have z49 := zero_rate (h.nn 49) (fun a => (h.f49 a).r5)
  have z50 := zero_rate (h.nn 50) (fun a => (h.f50 a).r5)
  have z60 := zero_rate (h.nn 60) (fun a => (h.f60 a).r5)
  rcases hm with rfl|rfl|rfl|rfl
  · linarith only [e,mul_pos pos (f25 pos),z27,z28,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f27 pos),z25,z28,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f28 pos),z25,z27,z30,z34,z35,z49,z50,z60]
  · linarith only [e,mul_pos pos (f30 pos),z25,z27,z28,z34,z35,z49,z50,z60]

theorem Table.rules (h : Table p w x) :
    Rules (fun m => 0 < w m) (Loss p w x) (p.u = 0) (p.v = 0) where
  live := fun nos25 nos27 nos28 nos30 nos34 nos35 nos49 nos50 nos60 => Or.elim h.occupied (fun q0 => nos25 q0) (fun v0 => Or.elim v0 (fun q1 => nos27 q1) (fun v1 => Or.elim v1 (fun q2 => nos28 q2) (fun v2 => Or.elim v2 (fun q3 => nos30 q3) (fun v3 => Or.elim v3 (fun q4 => nos34 q4) (fun v4 => Or.elim v4 (fun q5 => nos35 q5) (fun v5 => Or.elim v5 (fun q6 => nos49 q6) (fun v6 => Or.elim v6 (fun q7 => nos50 q7) (fun v7 => nos60 v7))))))))
  gain25 := fun n251 n252 n255 => no_gain h 25 n251.1 (h.f25 n251.1).r0.le n251.2 n252.2 (h.f25 n251.1).r3.le (h.f25 n251.1).r4.le n255.2
  nnn251 := fun n251 nos25 => nos25 n251.1
  lack251 := fun s25 non251 non281 non491 non601 => lack1 h non251 non281 non491 non601 25 (by decide) s25
  nnn252 := fun n252 nos25 => nos25 n252.1
  lack252 := fun s25 non252 non272 non342 non352 non492 non502 => lack2 h non252 non272 non342 non352 non492 non502 25 (by decide) s25
  nnn255 := fun n255 nos25 => nos25 n255.1
  lack255 := fun s25 non255 non275 non285 non305 => lack5 h non255 non275 non285 non305 25 (by decide) s25
  gain27 := fun n272 n275 => no_gain h 27 n272.1 (h.f27 n272.1).r0.le (h.f27 n272.1).r1.le n272.2 (h.f27 n272.1).r3.le (h.f27 n272.1).r4.le n275.2
  nnn272 := fun n272 nos27 => nos27 n272.1
  lack272 := fun s27 non252 non272 non342 non352 non492 non502 => lack2 h non252 non272 non342 non352 non492 non502 27 (by decide) s27
  nnn275 := fun n275 nos27 => nos27 n275.1
  lack275 := fun s27 non255 non275 non285 non305 => lack5 h non255 non275 non285 non305 27 (by decide) s27
  gain28 := fun n280 n281 n285 => no_gain h 28 n280.1 n280.2 n281.2 (h.f28 n280.1).r2.le (h.f28 n280.1).r3.le (h.f28 n280.1).r4.le n285.2
  nnn280 := fun n280 nos28 => nos28 n280.1
  lack280 := fun s28 non280 non300 non340 non500 non600 => lack0 h non280 non300 non340 non500 non600 28 (by decide) s28
  nnn281 := fun n281 nos28 => nos28 n281.1
  lack281 := fun s28 non251 non281 non491 non601 => lack1 h non251 non281 non491 non601 28 (by decide) s28
  nnn285 := fun n285 nos28 => nos28 n285.1
  lack285 := fun s28 non255 non275 non285 non305 => lack5 h non255 non275 non285 non305 28 (by decide) s28
  gain30 := fun n300 n305 => no_gain h 30 n300.1 n300.2 (h.f30 n300.1).r1.le (h.f30 n300.1).r2.le (h.f30 n300.1).r3.le (h.f30 n300.1).r4.le n305.2
  nnn300 := fun n300 nos30 => nos30 n300.1
  lack300 := fun s30 non280 non300 non340 non500 non600 => lack0 h non280 non300 non340 non500 non600 30 (by decide) s30
  nnn305 := fun n305 nos30 => nos30 n305.1
  lack305 := fun s30 non255 non275 non285 non305 => lack5 h non255 non275 non285 non305 30 (by decide) s30
  lack340 := fun s34 non280 non300 non340 non500 non600 => lack0 h non280 non300 non340 non500 non600 34 (by decide) s34
  nnn342 := fun n342 nos34 => nos34 n342.1
  lack342 := fun s34 non252 non272 non342 non352 non492 non502 => lack2 h non252 non272 non342 non352 non492 non502 34 (by decide) s34
  nnn343 := fun n343 nos34 => nos34 n343.1
  lack343 := fun s34 non343 non353 non493 non503 => lack3 h non343 non353 non493 non503 34 (by decide) s34
  nnn344 := fun n344 nos34 => nos34 n344.1
  lack344 := fun s34 non344 non354 => lack4 h non344 non354 34 (by decide) s34
  gain35 := fun n352 n353 n354 => no_gain h 35 n352.1 (h.f35 n352.1).r0.le (h.f35 n352.1).r1.le n352.2 n353.2 n354.2 (h.f35 n352.1).r5.le
  nnn352 := fun n352 nos35 => nos35 n352.1
  lack352 := fun s35 non252 non272 non342 non352 non492 non502 => lack2 h non252 non272 non342 non352 non492 non502 35 (by decide) s35
  nnn353 := fun n353 nos35 => nos35 n353.1
  lack353 := fun s35 non343 non353 non493 non503 => lack3 h non343 non353 non493 non503 35 (by decide) s35
  nnn354 := fun n354 nos35 => nos35 n354.1
  lack354 := fun s35 non344 non354 => lack4 h non344 non354 35 (by decide) s35
  gain49 := fun n491 n492 n493 => no_gain h 49 n491.1 (h.f49 n491.1).r0.le n491.2 n492.2 n493.2 (h.f49 n491.1).r4.le (h.f49 n491.1).r5.le
  nnn491 := fun n491 nos49 => nos49 n491.1
  lack491 := fun s49 non251 non281 non491 non601 => lack1 h non251 non281 non491 non601 49 (by decide) s49
  nnn492 := fun n492 nos49 => nos49 n492.1
  lack492 := fun s49 non252 non272 non342 non352 non492 non502 => lack2 h non252 non272 non342 non352 non492 non502 49 (by decide) s49
  nnn493 := fun n493 nos49 => nos49 n493.1
  lack493 := fun s49 non343 non353 non493 non503 => lack3 h non343 non353 non493 non503 49 (by decide) s49
  nnn500 := fun n500 nos50 => nos50 n500.1
  lack500 := fun s50 non280 non300 non340 non500 non600 => lack0 h non280 non300 non340 non500 non600 50 (by decide) s50
  nnn502 := fun n502 nos50 => nos50 n502.1
  lack502 := fun s50 non252 non272 non342 non352 non492 non502 => lack2 h non252 non272 non342 non352 non492 non502 50 (by decide) s50
  nnn503 := fun n503 nos50 => nos50 n503.1
  lack503 := fun s50 non343 non353 non493 non503 => lack3 h non343 non353 non493 non503 50 (by decide) s50
  gain60 := fun n600 n601 => no_gain h 60 n600.1 n600.2 n601.2 (h.f60 n600.1).r2.le (h.f60 n600.1).r3.le (h.f60 n600.1).r4.le (h.f60 n600.1).r5.le
  nnn600 := fun n600 nos60 => nos60 n600.1
  lack600 := fun s60 non280 non300 non340 non500 non600 => lack0 h non280 non300 non340 non500 non600 60 (by decide) s60
  nnn601 := fun n601 nos60 => nos60 n601.1
  lack601 := fun s60 non251 non281 non491 non601 => lack1 h non251 non281 non491 non601 60 (by decide) s60
  pairA := fun s25 s27 n251 => (not_lt_of_ge n251.2) (h.pairA s25 s27)
  pairB := fun s28 s30 n281 => (not_lt_of_ge n281.2) (h.pairB s28 s30)
  pairC := fun s49 s50 n500 n491 => Or.elim (h.pairC s49 s50) (fun q0 => (not_lt_of_ge n491.2) q0) (fun v0 => (not_lt_of_ge n500.2) v0)
  pairE := fun s35 s49 n491 n354 => Or.elim (h.pairE s49 s35) (fun q0 => (not_lt_of_ge n491.2) q0) (fun v0 => (not_lt_of_ge n354.2) v0)
  pair3450 := fun s34 s50 n344 => (not_lt_of_ge n344.2) (h.pair3450 s34 s50)
  pair5060 := fun s50 s60 n601 n502 n503 => Or.elim (h.pair5060 s50 s60) (fun q0 => (not_lt_of_ge n601.2) q0) (fun v0 => Or.elim v0 (fun q1 => (not_lt_of_ge n502.2) q1) (fun v1 => (not_lt_of_ge n503.2) v1))
  pair3550 := fun s35 s50 n500 n354 => Or.elim (h.pair3550 s35 s50) (fun q0 => (not_lt_of_ge n500.2) q0) (fun v0 => (not_lt_of_ge n354.2) v0)
  pair3460 := fun s34 s60 n601 n342 n343 n344 => Or.elim (h.pair3460 s34 s60) (fun q0 => (not_lt_of_ge n601.2) q0) (fun v0 => Or.elim v0 (fun q1 => (not_lt_of_ge n342.2) q1) (fun v1 => Or.elim v1 (fun q2 => (not_lt_of_ge n343.2) q2) (fun v2 => (not_lt_of_ge n344.2) v2)))
  pair2860 := fun s28 s60 n285 => (not_lt_of_ge n285.2) (h.pair2860 s28 s60)
  f1 := fun a => (not_lt_of_ge a.2) (on34 h.norm (h.f34 a.1))
  f2 := fun a b => (not_lt_of_ge a.2) (on2734 (h.f27 a.1) (h.f34 b))
  f32528 := fun a b => let y := h.f25 a.1; let z := h.f28 b; (not_lt_of_ge a.2) (compare23 z.x2 z.x0 y.x0 y.x2 y.x5 z.x5 z.r2 y.r3 z.r3 y.r4 z.r4)
  f32530 := fun a b => let y := h.f25 a.1; let z := h.f30 b; (not_lt_of_ge a.2) (compare23 z.x2 z.x0 y.x0 y.x2 y.x5 z.x5 z.r2 y.r3 z.r3 y.r4 z.r4)
  f32728 := fun a b => let y := h.f27 a.1; let z := h.f28 b; (not_lt_of_ge a.2) (compare23 z.x2 z.x0 y.x0 y.x2 y.x5 z.x5 z.r2 y.r3 z.r3 y.r4 z.r4)
  f32730 := fun a b => let y := h.f27 a.1; let z := h.f30 b; (not_lt_of_ge a.2) (compare23 z.x2 z.x0 y.x0 y.x2 y.x5 z.x5 z.r2 y.r3 z.r3 y.r4 z.r4)
  f42549 := fun a b => let y := h.f25 a.1; let z := h.f49 b.1; (not_lt_of_ge a.2) (compare35 y.x3 (le_of_eq y.x2.symm) y.x5 z.x2 z.x3 z.x5 y.r3 z.r5 (fun _ => le_of_eq (z.x1.trans y.x1.symm)) b.2)
  f42749 := fun a b => let y := h.f27 a.1; let z := h.f49 b.1; (not_lt_of_ge a.2) (compare35 y.x3 (le_of_eq y.x2.symm) y.x5 z.x2 z.x3 z.x5 y.r3 z.r5 (fun _ => le_trans (le_of_eq z.x1) y.x1.le) b.2)
  f42750 := fun a b => let y := h.f27 a.1; let z := h.f50 b.1; (not_lt_of_ge a.2) (compare35 y.x3 (le_of_eq y.x2.symm) y.x5 z.x2 z.x3 z.x5 y.r3 z.r5 (resident_above y.x5 y.r1 z) b.2)
  f42849 := fun a b => let y := h.f28 a.1; let z := h.f49 b.1; (not_lt_of_ge a.2) (compare35 y.x3 y.x2.le y.x5 z.x2 z.x3 z.x5 y.r3 z.r5 (fun _ => le_of_eq (z.x1.trans y.x1.symm)) b.2)
  f43049 := fun a b => let y := h.f30 a.1; let z := h.f49 b.1; (not_lt_of_ge a.2) (compare35 y.x3 y.x2.le y.x5 z.x2 z.x3 z.x5 y.r3 z.r5 (fun _ => le_trans (le_of_eq z.x1) y.x1.le) b.2)
  f43050 := fun a b => let y := h.f30 a.1; let z := h.f50 b.1; (not_lt_of_ge a.2) (compare35 y.x3 y.x2.le y.x5 z.x2 z.x3 z.x5 y.r3 z.r5 (resident_above y.x5 y.r1 z) b.2)
  f528 := fun a b c => let y := h.f28 b.1; (not_lt_of_ge c.2) (compare05 (le_of_eq y.x1.symm) y.x2 y.x0 y.x5 (h.f49 a) b.2)
  f60 := fun a b l => l ⟨b, le_trans (aligned (h.f28 b) (h.f30 a.1)).1 a.2⟩
  f65 := fun a b l => l ⟨b, le_trans (aligned (h.f28 b) (h.f30 a.1)).2 a.2⟩
  f723435 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 34) ≤ 0 := a.2
    change g2 p (x 35) ≤ 0
    simp only [g2,(h.f34 a.1).x2,(h.f34 a.1).x3,(h.f35 b).x2,(h.f35 b).x3] at e ⊢
    exact e
  f723450 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 34) ≤ 0 := a.2
    change g2 p (x 50) ≤ 0
    simp only [g2,(h.f34 a.1).x2,(h.f34 a.1).x3,(h.f50 b).x2,(h.f50 b).x3] at e ⊢
    exact e
  f723534 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 35) ≤ 0 := a.2
    change g2 p (x 34) ≤ 0
    simp only [g2,(h.f35 a.1).x2,(h.f35 a.1).x3,(h.f34 b).x2,(h.f34 b).x3] at e ⊢
    exact e
  f723550 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 35) ≤ 0 := a.2
    change g2 p (x 50) ≤ 0
    simp only [g2,(h.f35 a.1).x2,(h.f35 a.1).x3,(h.f50 b).x2,(h.f50 b).x3] at e ⊢
    exact e
  f724934 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 49) ≤ 0 := a.2
    change g2 p (x 34) ≤ 0
    simp only [g2,(h.f49 a.1).x2,(h.f49 a.1).x3,(h.f34 b).x2,(h.f34 b).x3] at e ⊢
    exact e
  f724935 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 49) ≤ 0 := a.2
    change g2 p (x 35) ≤ 0
    simp only [g2,(h.f49 a.1).x2,(h.f49 a.1).x3,(h.f35 b).x2,(h.f35 b).x3] at e ⊢
    exact e
  f724950 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 49) ≤ 0 := a.2
    change g2 p (x 50) ≤ 0
    simp only [g2,(h.f49 a.1).x2,(h.f49 a.1).x3,(h.f50 b).x2,(h.f50 b).x3] at e ⊢
    exact e
  f725034 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 50) ≤ 0 := a.2
    change g2 p (x 34) ≤ 0
    simp only [g2,(h.f50 a.1).x2,(h.f50 a.1).x3,(h.f34 b).x2,(h.f34 b).x3] at e ⊢
    exact e
  f725035 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 50) ≤ 0 := a.2
    change g2 p (x 35) ≤ 0
    simp only [g2,(h.f50 a.1).x2,(h.f50 a.1).x3,(h.f35 b).x2,(h.f35 b).x3] at e ⊢
    exact e
  f725049 := by
    intro a b l
    apply l
    refine ⟨b,?_⟩
    have e : g2 p (x 50) ≤ 0 := a.2
    change g2 p (x 49) ≤ 0
    simp only [g2,(h.f50 a.1).x2,(h.f50 a.1).x3,(h.f49 b).x2,(h.f49 b).x3] at e ⊢
    exact e
  f733435 := fun a b l => l ⟨b, le_trans (aligned34 (h.f34 a.1) (h.f35 b)).ge a.2⟩
  f733534 := fun a b l => l ⟨b, le_trans (aligned34 (h.f34 b) (h.f35 a.1)).le a.2⟩
  f825 := by
    intro u a
    have e : g1 p (x 25) ≤ 0 := a.2
    have r := h.norm.r1
    simp only [g1,(h.f25 a.1).x1,(h.f25 a.1).x5,u] at e r
    linarith only [e,r,p.hd]
  f828 := by
    intro u a
    have e : g1 p (x 28) ≤ 0 := a.2
    have r := h.norm.r1
    simp only [g1,(h.f28 a.1).x1,(h.f28 a.1).x5,u] at e r
    linarith only [e,r,p.hd]
  f8t := fun u a b => (not_lt_of_ge b.2) (compare0 h.norm (h.f49 a.1) (h.f60 b.1) (.inr ⟨u,a.2⟩))
  f10 := fun a b => (not_lt_of_ge a.2) (compare60 h.norm (h.f49 a.1) (h.f60 b)).2
  f11 := fun a b => (not_lt_of_ge a.2) (fifty_zero h.norm (h.f50 a.1) b.2)
  f122534 := by
    intro a b
    have e : g1 p (x 25) ≤ 0 := a.2
    have d := (h.f34 b).r1
    simp only [g1,(h.f25 a.1).x1,(h.f25 a.1).x5,(h.f34 b).x4] at e d
    linarith only [e,d,(h.f34 b).x1,mul_nonneg p.hu (h.f25 a.1).x4.le,mul_nonneg p.hd (h.f34 b).x5.le]
  f122550 := fun a b => let y := h.f25 a.1; (not_lt_of_ge a.2) (one_above y.x1 (le_of_eq y.x2.symm) y.x3 y.x5 y.r3 (h.f50 b.1) b.2)
  f122834 := by
    intro a b
    have e : g1 p (x 28) ≤ 0 := a.2
    have d := (h.f34 b).r1
    simp only [g1,(h.f28 a.1).x1,(h.f28 a.1).x5,(h.f34 b).x4] at e d
    linarith only [e,d,(h.f34 b).x1,mul_nonneg p.hu (h.f28 a.1).x4.le,mul_nonneg p.hd (h.f34 b).x5.le]
  f122850 := fun a b => let y := h.f28 a.1; (not_lt_of_ge a.2) (one_above y.x1 y.x2.le y.x3 y.x5 y.r3 (h.f50 b.1) b.2)
  f9 := fun v a b => (not_lt_of_ge b.2) (compare0 h.norm (h.f49 a) (h.f60 b.1) (.inl v))
  switch := fun hu hv => h.norm.uv.elim hu hv

open Lean Elab Command in
run_cmd do
  for decl in #[``no_gain, ``zero_rate, ``gain_nonneg, ``lack0, ``lack1, ``lack2, ``lack3, ``lack4, ``lack5, ``Table.rules] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
