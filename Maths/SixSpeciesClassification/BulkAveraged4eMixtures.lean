import Maths.SixSpeciesClassification.BulkAveraged4e

namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section

/-- Only occupied faces must be physical. -/
structure FaceBlock (p : Parameters) (m n k : ℕ) where
  weights : Weights
  (x y z : State)
  physicalX : 0<weights.s → FacePhysical p m x
  physicalY : 0<weights.t → FacePhysical p n y
  physicalZ : 0<weights.u → FacePhysical p k z

namespace FaceBlock
def mean {p : Parameters} {m n k : ℕ} (b : FaceBlock p m n k) : State :=
  blend b.weights b.x b.y b.z

theorem absent {p : Parameters} {m n k : ℕ} (b : FaceBlock p m n k) (i : Fin 6)
    (hm : ¬Present m i) (hn : ¬Present n i) (hk : ¬Present k i) : b.mean i=0 := by
  have h1 := weighted_eq b.weights.s (b.x i) 0 b.weights.hs (fun h => (b.physicalX h).absent i hm)
  have h2 := weighted_eq b.weights.t (b.y i) 0 b.weights.ht (fun h => (b.physicalY h).absent i hn)
  have h3 := weighted_eq b.weights.u (b.z i) 0 b.weights.hu (fun h => (b.physicalZ h).absent i hk)
  simp only [mul_zero] at h1 h2 h3
  dsimp [mean,blend]
  rw [h1,h2,h3]
  ring

theorem resident {p : Parameters} {m n k : ℕ} (b : FaceBlock p m n k) (i : Fin 6)
    (hm : Present m i) (hn : Present n i) (hk : Present k i) : growth p b.mean i=0 := by
  have h1 := weighted_eq b.weights.s (growth p b.x i) 0 b.weights.hs
    (fun h => (b.physicalX h).resident i hm)
  have h2 := weighted_eq b.weights.t (growth p b.y i) 0 b.weights.ht
    (fun h => (b.physicalY h).resident i hn)
  have h3 := weighted_eq b.weights.u (growth p b.z i) 0 b.weights.hu
    (fun h => (b.physicalZ h).resident i hk)
  simp only [mul_zero] at h1 h2 h3
  dsimp [mean]
  rw [growth_blend,h1,h2,h3]
  ring

theorem nonneg {p : Parameters} {m n k : ℕ} (b : FaceBlock p m n k) (i : Fin 6) : 0≤b.mean i := by
  have h1 := weighted_nonneg b.weights.s (b.x i) b.weights.hs (fun h => (b.physicalX h).nonneg i)
  have h2 := weighted_nonneg b.weights.t (b.y i) b.weights.ht (fun h => (b.physicalY h).nonneg i)
  have h3 := weighted_nonneg b.weights.u (b.z i) b.weights.hu (fun h => (b.physicalZ h).nonneg i)
  dsimp [mean,blend]
  linarith only [h1,h2,h3]

theorem positive {p : Parameters} {m n k : ℕ} (b : FaceBlock p m n k) (i : Fin 6)
    (hm : Present m i) (hn : Present n i) (hk : Present k i) : 0<b.mean i := by
  exact blend_positive b.weights (b.x i) (b.y i) (b.z i)
    (fun h => (b.physicalX h).positive i hm)
    (fun h => (b.physicalY h).positive i hn)
    (fun h => (b.physicalZ h).positive i hk)

theorem growth_mean {p : Parameters} {m n k : ℕ} (b : FaceBlock p m n k) (i : Fin 6) :
    growth p b.mean i=b.weights.s*growth p b.x i+b.weights.t*growth p b.y i+b.weights.u*growth p b.z i :=
  growth_blend p b.weights b.x b.y b.z i

end FaceBlock

abbrev TerminalBlock (p : Parameters) := FaceBlock p 28 29 60

theorem TerminalBlock.physical {p : Parameters} (b : TerminalBlock p) : TerminalPhysical p b.mean where
  absent1 := b.absent 1 (by decide) (by decide) (by decide)
  nonneg0 := b.nonneg 0
  nonneg5 := b.nonneg 5
  positive2 := b.positive 2 (by decide) (by decide) (by decide)
  positive3 := b.positive 3 (by decide) (by decide) (by decide)
  positive4 := b.positive 4 (by decide) (by decide) (by decide)
  resident2 := b.resident 2 (by decide) (by decide) (by decide)
  resident3 := b.resident 3 (by decide) (by decide) (by decide)
  resident4 := b.resident 4 (by decide) (by decide) (by decide)

/-- Actual selected source/fixed/terminal mixtures. The extra source is45 or53
in the final applications. Its physicality is required only at positive weight. -/
structure Mixture (p : Parameters) (extra : ℕ) where
  source : FaceBlock p 37 39 extra
  terminal : TerminalBlock p
  (fixed43 fixed58 : State)
  physical43 : FacePhysical p 43 fixed43
  physical58 : FacePhysical p 58 fixed58
  (am bm dm cm : ℝ)
  ham : 0<am
  hbm : 0<bm
  hdm : 0<dm
  hcm : 0<cm
  saturated : ∀ i, am*growth p source.mean i+bm*growth p fixed43 i+
    dm*growth p fixed58 i+cm*growth p terminal.mean i≤0

def Mixture.reduced {p : Parameters} {extra : ℕ} (v : Mixture p extra)
    (h0 : Present extra 0) (h2 : Present extra 2) (h5 : Present extra 5) : ReducedMixture p where
  source := v.source.mean
  fixed43 := v.fixed43
  fixed58 := v.fixed58
  terminal := v.terminal.mean
  am := v.am
  bm := v.bm
  dm := v.dm
  cm := v.cm
  ham := v.ham
  hbm := v.hbm
  hdm := v.hdm
  hcm := v.hcm
  source0 := v.source.resident 0 (by decide) (by decide) h0
  source2 := v.source.resident 2 (by decide) (by decide) h2
  source5 := v.source.resident 5 (by decide) (by decide) h5
  physical43 := v.physical43
  physical58 := v.physical58
  physicalTerminal := v.terminal.physical
  saturated := v.saturated

end
end Maths.SixSpeciesClassification.BulkAveraged4e
