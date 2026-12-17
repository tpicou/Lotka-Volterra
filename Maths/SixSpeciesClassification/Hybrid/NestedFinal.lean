import Maths.SixSpeciesClassification.Hybrid.NestedBlend

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop} {y z : Pop}

/-- Both optional rows in B and all three rows in D are retained with
their exact weights. Only nonnegative contributions can be discarded. -/
theorem impossible (h : Table p w x) : False := by
  have t := h.rules
  have pa : 0 < w 25 := Classical.byContradiction t.forcea
  have pc : 0 < w 49 := Classical.byContradiction t.forcec
  have pb : 0 < w 28 + w 30 := by
    by_contra! he
    exact t.forceb (fun a => by linarith only [he,a,h.nn 30]) (fun b => by linarith only [he,b,h.nn 28])
  have pd : 0 < w 34 + w 35 + w 50 := by
    by_contra! he
    exact t.forced (fun a => by linarith only [he,a,h.nn 35,h.nn 50])
      (fun b => by linarith only [he,b,h.nn 34,h.nn 50])
      (fun c => by linarith only [he,c,h.nn 34,h.nn 35])
  have a := h.f25 pa
  have c := h.f49 pc
  have k272 : 0 ≤ w 27 * g2 p (x 27) :=
    gain_nonneg (h.nn 27) (fun pos => lt_of_not_ge fun bad => t.forcen272 ⟨pos,bad⟩)
  have k275 : 0 ≤ w 27 * g5 p (x 27) :=
    gain_nonneg (h.nn 27) (fun pos => lt_of_not_ge fun bad => t.forcen275 ⟨pos,bad⟩)
  have k281 : 0 ≤ w 28 * g1 p (x 28) :=
    gain_nonneg (h.nn 28) (fun pos => lt_of_not_ge fun bad => t.forcen281 ⟨pos,bad⟩)
  have k600 : 0 ≤ w 60 * g0 p (x 60) :=
    gain_nonneg (h.nn 60) (fun pos => lt_of_not_ge fun bad => t.forcen600 ⟨pos,bad⟩)
  have k601 : 0 ≤ w 60 * g1 p (x 60) :=
    gain_nonneg (h.nn 60) (fun pos => lt_of_not_ge fun bad => t.forcen601 ⟨pos,bad⟩)
  have m0 : w 25 * g0 p (x 25) + w 27 * g0 p (x 27) + w 28 * g0 p (x 28) + w 30 * g0 p (x 30) + w 34 * g0 p (x 34) + w 35 * g0 p (x 35) + w 49 * g0 p (x 49) + w 50 * g0 p (x 50) + w 60 * g0 p (x 60) ≤ 0 := h.mean 0
  have k250 := zero_rate (h.nn 25) (fun e => (h.f25 e).r0)
  have k270 := zero_rate (h.nn 27) (fun e => (h.f27 e).r0)
  have k490 := zero_rate (h.nn 49) (fun e => (h.f49 e).r0)
  have m1 : w 25 * g1 p (x 25) + w 27 * g1 p (x 27) + w 28 * g1 p (x 28) + w 30 * g1 p (x 30) + w 34 * g1 p (x 34) + w 35 * g1 p (x 35) + w 49 * g1 p (x 49) + w 50 * g1 p (x 50) + w 60 * g1 p (x 60) ≤ 0 := h.mean 1
  have k271 := zero_rate (h.nn 27) (fun e => (h.f27 e).r1)
  have k301 := zero_rate (h.nn 30) (fun e => (h.f30 e).r1)
  have k341 := zero_rate (h.nn 34) (fun e => (h.f34 e).r1)
  have k351 := zero_rate (h.nn 35) (fun e => (h.f35 e).r1)
  have k501 := zero_rate (h.nn 50) (fun e => (h.f50 e).r1)
  have m2 : w 25 * g2 p (x 25) + w 27 * g2 p (x 27) + w 28 * g2 p (x 28) + w 30 * g2 p (x 30) + w 34 * g2 p (x 34) + w 35 * g2 p (x 35) + w 49 * g2 p (x 49) + w 50 * g2 p (x 50) + w 60 * g2 p (x 60) ≤ 0 := h.mean 2
  have k282 := zero_rate (h.nn 28) (fun e => (h.f28 e).r2)
  have k302 := zero_rate (h.nn 30) (fun e => (h.f30 e).r2)
  have k342 : w 34 * g2 p (x 34) = w 34 * p.r 2 := by
    rcases (h.nn 34).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    · simp only [g2,(h.f34 e).x2,(h.f34 e).x3,sub_zero,mul_zero,add_zero]
  have k352 : w 35 * g2 p (x 35) = w 35 * p.r 2 := by
    rcases (h.nn 35).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    · simp only [g2,(h.f35 e).x2,(h.f35 e).x3,sub_zero,mul_zero,add_zero]
  have k492 : w 49 * g2 p (x 49) = w 49 * p.r 2 := by
    rcases (h.nn 49).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    · simp only [g2,(h.f49 e).x2,(h.f49 e).x3,sub_zero,mul_zero,add_zero]
  have k502 : w 50 * g2 p (x 50) = w 50 * p.r 2 := by
    rcases (h.nn 50).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    · simp only [g2,(h.f50 e).x2,(h.f50 e).x3,sub_zero,mul_zero,add_zero]
  have k602 := zero_rate (h.nn 60) (fun e => (h.f60 e).r2)
  have m3 : w 25 * g3 p (x 25) + w 27 * g3 p (x 27) + w 28 * g3 p (x 28) + w 30 * g3 p (x 30) + w 34 * g3 p (x 34) + w 35 * g3 p (x 35) + w 49 * g3 p (x 49) + w 50 * g3 p (x 50) + w 60 * g3 p (x 60) ≤ 0 := h.mean 3
  have k253 := zero_rate (h.nn 25) (fun e => (h.f25 e).r3)
  have k273 := zero_rate (h.nn 27) (fun e => (h.f27 e).r3)
  have k283 := zero_rate (h.nn 28) (fun e => (h.f28 e).r3)
  have k303 := zero_rate (h.nn 30) (fun e => (h.f30 e).r3)
  have k603 := zero_rate (h.nn 60) (fun e => (h.f60 e).r3)
  have m4 : w 25 * g4 p (x 25) + w 27 * g4 p (x 27) + w 28 * g4 p (x 28) + w 30 * g4 p (x 30) + w 34 * g4 p (x 34) + w 35 * g4 p (x 35) + w 49 * g4 p (x 49) + w 50 * g4 p (x 50) + w 60 * g4 p (x 60) ≤ 0 := h.mean 4
  have k254 := zero_rate (h.nn 25) (fun e => (h.f25 e).r4)
  have k274 := zero_rate (h.nn 27) (fun e => (h.f27 e).r4)
  have k284 := zero_rate (h.nn 28) (fun e => (h.f28 e).r4)
  have k304 := zero_rate (h.nn 30) (fun e => (h.f30 e).r4)
  have k494 := zero_rate (h.nn 49) (fun e => (h.f49 e).r4)
  have k604 := zero_rate (h.nn 60) (fun e => (h.f60 e).r4)
  have m5 : w 25 * g5 p (x 25) + w 27 * g5 p (x 27) + w 28 * g5 p (x 28) + w 30 * g5 p (x 30) + w 34 * g5 p (x 34) + w 35 * g5 p (x 35) + w 49 * g5 p (x 49) + w 50 * g5 p (x 50) + w 60 * g5 p (x 60) ≤ 0 := h.mean 5
  have k345 := zero_rate (h.nn 34) (fun e => (h.f34 e).r5)
  have k355 := zero_rate (h.nn 35) (fun e => (h.f35 e).r5)
  have k495 := zero_rate (h.nn 49) (fun e => (h.f49 e).r5)
  have k505 := zero_rate (h.nn 50) (fun e => (h.f50 e).r5)
  have k605 := zero_rate (h.nn 60) (fun e => (h.f60 e).r5)
  have d4 : g4 p (mixd w x) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ pd
    linarith only [rated4 p x pd,m4,k254,k274,k284,k304,k494,k604]
  have core : Core p (x 25) (mixb w x) (x 49) (mixd w x) :=
    ⟨a.x0,a.x1,a.x2,a.x3,a.x4,a.x5,a.r0,a.r3,a.r4,
      popb0 h pb,popb1 h pb,popb2 h pb,popb3 h pb,popb4 h pb,popb5 h pb,
      eqb2 h pb,eqb3 h pb,eqb4 h pb,
      c.x0,c.x1,c.x2,c.x3,c.x4,c.x5,c.r0,c.r4,c.r5,
      popd0 h pd,popd1 h pd,popd2 h pd,popd3 h pd,popd4 h pd,popd5 h pd,
      eqd1 h pd,eqd5 h pd,d4⟩
  apply excludes core (wa := w 25) (wb := w 28 + w 30) (wc := w 49) (wd := w 34 + w 35 + w 50)
  refine ⟨pa,pb,pc,pd,?_,?_,?_,?_,?_⟩
  · linarith only [rated0 p x pd,rateb0 p x pb,m0,k250,k270,k490,k600]
  · linarith only [m1,k271,k281,k301,k341,k351,k501,k601]
  · linarith only [m2,k272,k282,k302,k342,k352,k492,k502,k602]
  · linarith only [rated3 p x pd,m3,k253,k273,k283,k303,k603]
  · linarith only [rateb5 p x pb,m5,k275,k345,k355,k495,k505,k605]

open Lean Elab Command in
run_cmd do
  for decl in #[``impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
