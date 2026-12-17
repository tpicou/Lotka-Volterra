import Maths.SixSpeciesClassification.Hybrid.Frontier30FaceData

/-! Passage from the actual normalized resident equations on eleven
masks to the scalar obstruction. There is no assumption of positivity
or occupancy of a particular face. The repeated coordinates of 42 and
43 are obtained by solving their common 1,3,5 block. -/
namespace Maths.SixSpeciesClassification.Hybrid.Frontier30
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

def data (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) : Data :=
  ⟨p.a,p.c,p.d,p.e,p.f,p.h,p.i,p.j,p.k,p.l,p.m,p.n,p.o,p.p,p.ε,p.ν,
    lowerTotal w,w 37,w 38,w 42+w 43,S w x 0,S w x 2,w 43*x 43 0,
    S w x 3-lowerTotal w,S w x 4-lowerTotal w,lowerTotal w-S w x 5,
    x 37 0,x 37 2,x 37 5-1,x 38 2,x 38 5-1,x 42 3-1,x 42 5-1⟩

theorem Faces.block (h : Faces p w x) (m : ℕ) (hm : m ∈ masks)
    (f1 : m.testBit 1 = true) (f2 : m.testBit 2 = false)
    (f3 : m.testBit 3 = true) (f4 : m.testBit 4 = false) (f5 : m.testBit 5 = true) :
    x m 1 = 1 + p.e*(x m 5-1) ∧
    x m 3-1 = p.j-p.ν-(p.i*p.e+p.k)*(x m 5-1) ∧
    (1+p.m*p.e)*(x m 5-1) = -p.n+p.o*(x m 3-1)-p.p := by
  have a : g1 p (x m) = 0 := h.resident m hm 1 f1
  have c : g3 p (x m) = 0 := h.resident m hm 3 f3
  have e : g5 p (x m) = 0 := h.resident m hm 5 f5
  have b := h.absent m hm 2 f2
  have d := h.absent m hm 4 f4
  have a1 : x m 1 = 1 + p.e*(x m 5-1) := by
    rw [g1] at a
    linarith only [a]
  rw [g3,a1,b,d] at c
  rw [g5,a1,b,d] at e
  exact ⟨a1,by linarith only [c],by linarith only [e]⟩

theorem Faces.shared (h : Faces p w x) :
    x 43 1 = x 42 1 ∧ x 43 3 = x 42 3 ∧ x 43 5 = x 42 5 := by
  obtain ⟨a1,a3,a5⟩ := h.block 42 (by decide +kernel) rfl rfl rfl rfl rfl
  obtain ⟨b1,b3,b5⟩ := h.block 43 (by decide +kernel) rfl rfl rfl rfl rfl
  have same5 : x 43 5 = x 42 5 := by
    have det : 0 < 1+p.m*p.e + p.o*(p.i*p.e+p.k) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg p.m0 p.e0))
        (mul_nonneg p.o0 (add_nonneg (mul_nonneg p.i0 p.e0) p.k0))
    apply mul_left_cancel₀ det.ne'
    rw [a3] at a5
    rw [b3] at b5
    linarith only [a5,b5]
  have same3 : x 43 3 = x 42 3 := by
    rw [same5] at b3
    linarith only [a3,b3]
  exact ⟨by rw [b1,same5,a1],same3,same5⟩

theorem Faces.law (h : Faces p w x) : Law (data p w x) := by
  have ag := h.aggregate
  have e370 : g0 p (x 37) = 0 := h.resident 37 (by decide +kernel) 0 rfl
  have e371 := h.absent 37 (by decide +kernel) 1 rfl
  have e372 : g2 p (x 37) = 0 := h.resident 37 (by decide +kernel) 2 rfl
  have e373 := h.absent 37 (by decide +kernel) 3 rfl
  have e374 := h.absent 37 (by decide +kernel) 4 rfl
  have e375 : g5 p (x 37) = 0 := h.resident 37 (by decide +kernel) 5 rfl
  have e380 := h.absent 38 (by decide +kernel) 0 rfl
  have e381 : g1 p (x 38) = 0 := h.resident 38 (by decide +kernel) 1 rfl
  have e382 : g2 p (x 38) = 0 := h.resident 38 (by decide +kernel) 2 rfl
  have e383 := h.absent 38 (by decide +kernel) 3 rfl
  have e384 := h.absent 38 (by decide +kernel) 4 rfl
  have e385 : g5 p (x 38) = 0 := h.resident 38 (by decide +kernel) 5 rfl
  have e420 := h.absent 42 (by decide +kernel) 0 rfl
  have e421 : g1 p (x 42) = 0 := h.resident 42 (by decide +kernel) 1 rfl
  have e422 := h.absent 42 (by decide +kernel) 2 rfl
  have e423 : g3 p (x 42) = 0 := h.resident 42 (by decide +kernel) 3 rfl
  have e424 := h.absent 42 (by decide +kernel) 4 rfl
  have e425 : g5 p (x 42) = 0 := h.resident 42 (by decide +kernel) 5 rfl
  have e431 : g1 p (x 43) = 0 := h.resident 43 (by decide +kernel) 1 rfl
  have e432 := h.absent 43 (by decide +kernel) 2 rfl
  have e433 : g3 p (x 43) = 0 := h.resident 43 (by decide +kernel) 3 rfl
  have e434 := h.absent 43 (by decide +kernel) 4 rfl
  have e435 : g5 p (x 43) = 0 := h.resident 43 (by decide +kernel) 5 rfl
  obtain ⟨s1,s3,s5⟩ := h.shared
  obtain ⟨u1,u3,u5⟩ := h.block 42 (by decide +kernel) rfl rfl rfl rfl rfl
  have t1 : x 38 1 = 1 + p.e*(x 38 5-1) := by
    rw [g1] at e381
    linarith only [e381]
  refine ⟨p.a0,p.c0,p.d0,p.e0,p.f0,p.h0,p.i0,p.j0,p.k0,p.l0,p.m0,p.n0,p.o0,p.p0,p.ε0,p.ν0,
    ag.nn,h.nn 37 (by decide +kernel),h.nn 38 (by decide +kernel),
    add_nonneg (h.nn 42 (by decide +kernel)) (h.nn 43 (by decide +kernel)),p.cv,p.pe,
    ?_,ag.nonneg 0,ag.nonneg 2,h.term 43 (by decide +kernel) 0,sub_le_self _ (ag.nonneg 5),
    ?_,ag.res3,ag.res4,?_,?_,?_,?_,?_,u3,u5,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [data]
    rw [← add_assoc]
    exact h.mass
  · intro hz
    dsimp only [data] at hz ⊢
    exact ⟨by rw [ag.empty hz 5,hz,sub_zero],ag.empty hz 2⟩
  · dsimp only [data]
    rw [g0,e373] at e370
    linarith only [e370]
  · dsimp only [data]
    rw [g2] at e372
    linarith only [e372]
  · dsimp only [data]
    rw [g5,e371,e373,e374] at e375
    linarith only [e375]
  · dsimp only [data]
    rw [g2,e380] at e382
    linarith only [e382]
  · dsimp only [data]
    rw [g5,t1,e383,e384] at e385
    linarith only [e385]
  · intro hp
    obtain ⟨a3,a4⟩ := ag.live hp
    dsimp only [data]
    exact ⟨by linarith only [a3],by linarith only [a4]⟩
  · intro hp
    exact ⟨h.live 37 (by decide +kernel) hp 0 rfl,h.live 37 (by decide +kernel) hp 2 rfl⟩
  · intro hp
    dsimp only [data]
    rw [← t1]
    exact ⟨h.live 38 (by decide +kernel) hp 1 rfl,h.live 38 (by decide +kernel) hp 2 rfl⟩
  · intro hp
    dsimp only [data] at hp ⊢
    rcases (h.nn 42 (by decide +kernel)).eq_or_lt with hz | ht
    · have ht : 0 < w 43 := by linarith only [hp,hz]
      have hl := h.live 43 (by decide +kernel) ht 3 rfl
      rw [s3] at hl
      linarith only [hl]
    · linarith only [h.live 42 (by decide +kernel) ht 3 rfl]
  · have t := h.mean 0
    change rates p w x 0 + w 37*g0 p (x 37) + w 38*g0 p (x 38) +
      w 42*g0 p (x 42) + w 43*g0 p (x 43) ≤ 0 at t
    rw [ag.mean0,e370] at t
    simp only [g0,e380,e383,e420,e422,e432,s3,s5] at t
    dsimp only [Data.τ,Data.U,data]
    linarith only [t]
  · have t := h.mean 1
    change rates p w x 1 + w 37*g1 p (x 37) + w 38*g1 p (x 38) +
      w 42*g1 p (x 42) + w 43*g1 p (x 43) ≤ 0 at t
    rw [ag.mean1,e381,e421,e431] at t
    simp only [g1,e371] at t
    dsimp only [data]
    linarith only [t]
  · have t := h.mean 2
    change rates p w x 2 + w 37*g2 p (x 37) + w 38*g2 p (x 38) +
      w 42*g2 p (x 42) + w 43*g2 p (x 43) ≤ 0 at t
    rw [ag.mean2,e372,e382] at t
    simp only [g2,e420,e422,e432,s5] at t
    dsimp only [Data.τ,data]
    linarith only [t]
  · have t := h.mean 3
    change rates p w x 3 + w 37*g3 p (x 37) + w 38*g3 p (x 38) +
      w 42*g3 p (x 42) + w 43*g3 p (x 43) ≤ 0 at t
    rw [ag.mean3,e423,e433] at t
    simp only [g3,e371,e373,e374,e383,e384,t1] at t
    dsimp only [Data.H,Data.K,Data.R,data]
    linarith only [t]
  · have t := h.mean 4
    change rates p w x 4 + w 37*g4 p (x 37) + w 38*g4 p (x 38) +
      w 42*g4 p (x 42) + w 43*g4 p (x 43) ≤ 0 at t
    rw [ag.mean4] at t
    simp only [g4,e371,e373,e374,e383,e384,e424,e434,t1,s1,s3,u1] at t
    dsimp only [data]
    linarith only [t]
  · have t := h.mean 5
    change rates p w x 5 + w 37*g5 p (x 37) + w 38*g5 p (x 38) +
      w 42*g5 p (x 42) + w 43*g5 p (x 43) ≤ 0 at t
    rw [ag.mean5,e375,e385,e425,e435] at t
    dsimp only [Data.τ,data]
    linarith only [t]

/-- Saturation is impossible on the eleven local masks for all allowed
zero patterns, weights and normalized resident populations. -/
theorem Faces.impossible (h : Faces p w x) : False := excludes h.law

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.block, ``Faces.shared, ``Faces.law, ``Faces.impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Frontier30
