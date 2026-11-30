import Maths.SixSpeciesClassification.BulkAveraged4eMixtures

/-! Convert the original selected face masses into actual block means.
Only occupied faces require physicality; zero coefficients are retained. -/
namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section

structure SelectedWeights where
  (s t u : ℝ)
  hs : 0≤s
  ht : 0≤t
  hu : 0≤u
  total_positive : 0<s+t+u

def SelectedWeights.total (w : SelectedWeights) : ℝ := w.s+w.t+w.u

def SelectedWeights.normalize (w : SelectedWeights) : Weights where
  s := w.s/w.total
  t := w.t/w.total
  u := w.u/w.total
  hs := div_nonneg w.hs w.total_positive.le
  ht := div_nonneg w.ht w.total_positive.le
  hu := div_nonneg w.hu w.total_positive.le
  normalized := by
    rw [← add_div,← add_div]
    exact div_self w.total_positive.ne'

structure SelectedBlock (p : Parameters) (m n k : ℕ) where
  weights : SelectedWeights
  (x y z : State)
  physicalX : 0<weights.s → FacePhysical p m x
  physicalY : 0<weights.t → FacePhysical p n y
  physicalZ : 0<weights.u → FacePhysical p k z

def SelectedBlock.normalize {p : Parameters} {m n k : ℕ} (b : SelectedBlock p m n k) : FaceBlock p m n k where
  weights := b.weights.normalize
  x := b.x
  y := b.y
  z := b.z
  physicalX := fun h => b.physicalX ((div_pos_iff_of_pos_right b.weights.total_positive).mp h)
  physicalY := fun h => b.physicalY ((div_pos_iff_of_pos_right b.weights.total_positive).mp h)
  physicalZ := fun h => b.physicalZ ((div_pos_iff_of_pos_right b.weights.total_positive).mp h)

def SelectedBlock.rate {p : Parameters} {m n k : ℕ} (b : SelectedBlock p m n k) (i : Fin 6) : ℝ :=
  b.weights.s*growth p b.x i+b.weights.t*growth p b.y i+b.weights.u*growth p b.z i

theorem SelectedBlock.rate_eq {p : Parameters} {m n k : ℕ} (b : SelectedBlock p m n k) (i : Fin 6) :
    b.weights.total*growth p b.normalize.mean i=b.rate i := by
  have ht : b.weights.total≠0 := b.weights.total_positive.ne'
  rw [FaceBlock.growth_mean]
  dsimp [normalize,SelectedWeights.normalize,rate]
  field_simp [ht]

/-- Original individual face masses, without normalized block-weight hypotheses. -/
structure SelectedMixture (p : Parameters) (extra : ℕ) where
  source : SelectedBlock p 37 39 extra
  terminal : SelectedBlock p 28 29 60
  (fixed43 fixed58 : State)
  physical43 : FacePhysical p 43 fixed43
  physical58 : FacePhysical p 58 fixed58
  (bm dm : ℝ)
  hbm : 0<bm
  hdm : 0<dm
  saturated : ∀ i, source.rate i+bm*growth p fixed43 i+dm*growth p fixed58 i+terminal.rate i≤0

def SelectedMixture.normalize {p : Parameters} {extra : ℕ} (v : SelectedMixture p extra) : Mixture p extra where
  source := v.source.normalize
  terminal := v.terminal.normalize
  fixed43 := v.fixed43
  fixed58 := v.fixed58
  physical43 := v.physical43
  physical58 := v.physical58
  am := v.source.weights.total
  bm := v.bm
  dm := v.dm
  cm := v.terminal.weights.total
  ham := v.source.weights.total_positive
  hbm := v.hbm
  hdm := v.hdm
  hcm := v.terminal.weights.total_positive
  saturated := by
    intro i
    rw [v.source.rate_eq,v.terminal.rate_eq]
    exact v.saturated i

/-- A zero weight on53 imposes no physical requirement on the unused45 slot. -/
def Mixture.without53 {p : Parameters} (v : Mixture p 53) (hzero : v.source.weights.u=0) : Mixture p 45 where
  source := {
    weights := v.source.weights
    x := v.source.x
    y := v.source.y
    z := v.source.z
    physicalX := v.source.physicalX
    physicalY := v.source.physicalY
    physicalZ := by
      intro h
      rw [hzero] at h
      exact (lt_irrefl 0 h).elim }
  terminal := v.terminal
  fixed43 := v.fixed43
  fixed58 := v.fixed58
  physical43 := v.physical43
  physical58 := v.physical58
  am := v.am
  bm := v.bm
  dm := v.dm
  cm := v.cm
  ham := v.ham
  hbm := v.hbm
  hdm := v.hdm
  hcm := v.hcm
  saturated := v.saturated

end
end Maths.SixSpeciesClassification.BulkAveraged4e
