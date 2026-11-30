import Maths.SixSpeciesClassification.DistinctPrincipal
import Maths.SixSpeciesClassification.ProfileAChainCriterion
import Maths.SixSpeciesClassification.ProfileARowCertificates

namespace Maths.SixSpeciesClassification.DistinctBoundary
open Maths.Counterexample DistinctRealization MeasureTheory Set ProfileACompactFlow

open InvariantPhysicalMeans (weight faceMean)
open ProfileARowCertificates (maskFace)
noncomputable section

inductive Terminal | f | e | both

def Terminal.faces : Terminal → List ℕ
  | .f => [26,28,37,44,50]
  | .e => [26,28,37,44,51]
  | .both => [26,28,37,44,50,51]

def Terminal.source : Terminal → ℕ
  | .e => 51
  | _ => 50

/-- Four of the six core gain inequalities follow from physicality alone. -/
private theorem automatic_gains {z : BulkDistinct.Parameters} (hz : BulkDistinct.Positives z)
    {A B C D : State} (a : BulkDistinct.FacePhysical z 26 A) (b : BulkDistinct.FacePhysical z 28 B)
    (c : BulkDistinct.FacePhysical z 37 C) (d : BulkDistinct.FacePhysical z 44 D) :
    0 < BulkDistinct.growth z A 0 ∧ 0 < BulkDistinct.growth z B 1 ∧
    0 < BulkDistinct.growth z C 3 ∧ 0 < BulkDistinct.growth z D 4 := by
  have q := BulkDistinct.Q_pos hz
  have r := BulkDistinct.R_pos hz
  have l : 0 < z.L := by
    dsimp [BulkDistinct.Parameters.L]; have := hz.i; have := hz.f; have := hz.j; positivity
  have vd := BulkDistinct.VD_pos hz
  have d0 := BulkDistinct.d0_pos hz
  have k : 0 < z.K := add_pos_of_pos_of_nonneg hz.k hz.p
  have bpos : 0 < z.B1n := by
    dsimp [BulkDistinct.Parameters.B1n]
    have := hz.c; have := hz.h; have := hz.e; have := hz.m; have := hz.g; have := hz.j
    positivity
  have dpos : 0 < z.D4n := by
    dsimp [BulkDistinct.Parameters.D4n,BulkDistinct.Parameters.Li,BulkDistinct.Parameters.Lj]
    have := hz.h; have := hz.l; have := hz.g; have := hz.e; have := hz.f; have := hz.i; have := hz.j
    positivity
  have apos : 0 < z.A0n := lt_trans (mul_pos (by linarith [hz.b]) q) (BulkDistinct.A0n_lower hz)
  rw [← BulkDistinct.growth26_0 a] at apos
  rw [← BulkDistinct.growth28_1 b] at bpos
  rw [← BulkDistinct.growth44_4 d] at dpos
  have cpos := BulkDistinct.C3n_pos hz
  rw [← BulkDistinct.growth37_3 c] at cpos
  exact ⟨(mul_pos_iff_of_pos_left q).mp apos,(mul_pos_iff_of_pos_left r).mp bpos,
    (mul_pos_iff_of_pos_left (BulkDistinct.P_pos hz)).mp cpos,(mul_pos_iff_of_pos_left vd).mp dpos⟩

/-- Exact positive-mass supports and the three remaining strict invasion tests,
expressed in the coordinates of the original invariant face means. -/
structure SelectedCells (B : Interaction) (r U : State)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) (b : Terminal) : Prop where
  outside : ∀ S ∉ (b.faces.map maskFace).toFinset, weight μ (populations U) S = 0
  occupied : ∀ s ∈ b.faces, 0 < weight μ (populations U) (maskFace s)
  gainA : 0 < perCapita B r (faceMean μ (populations U) (maskFace 26)) 5
  gainB : 0 < perCapita B r (faceMean μ (populations U) (maskFace 28)) 0
  gainSource : 0 < perCapita B r (faceMean μ (populations U) (maskFace b.source)) 2

theorem selected_integral_positive {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (b : Terminal) (cells : SelectedCells B r U μ b) :
    ∃ i, 0 < ∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  obtain ⟨_,_,phys,decomp⟩ := invariant_physical_decomposition B r U model μ inv
  let w := fun s => weight μ (populations U) (maskFace s)
  let x := fun s => faceMean μ (populations U) (maskFace s)
  let y := fun s => PositiveEquilibriumNormalization.coordinates q (x s)
  let z := params B q
  have hz := (normalized_representation hB q hq).1
  have face (s : ℕ) (hs : s ∈ b.faces) : BulkDistinct.FacePhysical z s (y s) := by
    obtain ⟨resident,absent⟩ := phys (maskFace s) (cells.occupied _ hs)
    have mem (i : Fin 6) : i ∈ maskFace s ↔ ProfileACanonical.present s i := by simp [maskFace]
    exact DistinctRealization.physical hB r q hq heq
      ⟨fun i hi => absent i (fun h => hi ((mem i).mp h)),
       fun i hi => (resident i ((mem i).mpr hi)).1,fun i hi => (resident i ((mem i).mpr hi)).2⟩
  have gain (s : ℕ) (i : Fin 6) (h : 0 < perCapita B r (x s) i) :
      0 < BulkDistinct.growth z (y s) i := by
    rw [original_growth hB r q _ hq heq] at h
    exact (mul_pos_iff_of_pos_left (PositiveEquilibriumNormalization.speed_positive B q
      (diagonal_negative hB) hq i)).mp h
  have a := face 26 (by cases b <;> decide)
  have b' := face 28 (by cases b <;> decide)
  have c := face 37 (by cases b <;> decide)
  have d := face 44 (by cases b <;> decide)
  obtain ⟨a0,b1,c3,d4⟩ := automatic_gains hz a b' c d
  let core : BulkDistinct.ActualCore z :=
    ⟨_,_,_,_,a,b',c,d,a0,gain _ _ cells.gainA,gain _ _ cells.gainB,b1,c3,d4⟩
  have src := gain _ _ cells.gainSource
  by_contra! sat
  have total (i : Fin 6) :
      (b.faces.map (fun s => w s * BulkDistinct.growth z (y s) i)).sum ≤ 0 := by
    have h := sat i
    rw [decomp, ← Finset.sum_subset (Finset.subset_univ (b.faces.map maskFace).toFinset) (by
      intro S _ outside
      rw [cells.outside S outside,zero_mul])] at h
    apply (mul_le_mul_iff_right₀ (PositiveEquilibriumNormalization.speed_positive B q
      (diagonal_negative hB) hq i)).mp
    rw [mul_zero]
    cases b <;>
      simp (disch := decide) only [Terminal.faces,List.map_cons,List.map_nil,List.toFinset_cons,
        List.toFinset_nil,Finset.sum_insert,Finset.sum_empty,List.sum_cons,List.sum_nil,add_zero] at h ⊢ <;>
      simp only [original_growth hB r q _ hq heq] at h <;>
      dsimp only [x,y,z,w] <;> linarith only [h]
  have wt (s : ℕ) (h : s ∈ b.faces) : 0 < w s := cells.occupied s h
  cases b with
  | f =>
    apply BulkDistinct.no_saturated_F z hz core (y 50)
      (face 50 (by decide)) src (w 26) (w 28) (w 37) (w 44) (w 50)
      (wt 26 (by decide)) (wt 28 (by decide)) (wt 37 (by decide)) (wt 44 (by decide)) (wt 50 (by decide))
    intro i
    simpa [Terminal.faces,core,add_assoc] using total i
  | e =>
    apply BulkDistinct.no_saturated_E z hz core (y 51)
      (face 51 (by decide)) src (w 26) (w 28) (w 37) (w 44) (w 51)
      (wt 26 (by decide)) (wt 28 (by decide)) (wt 37 (by decide)) (wt 44 (by decide)) (wt 51 (by decide))
    intro i
    simpa [Terminal.faces,core,add_assoc] using total i
  | both =>
    apply BulkDistinct.no_saturated_FE z hz core (y 50) (y 51)
      (face 50 (by decide)) (face 51 (by decide)) src (w 26) (w 28) (w 37) (w 44) (w 50) (w 51)
      (wt 26 (by decide)) (wt 28 (by decide)) (wt 37 (by decide)) (wt 44 (by decide)) (wt 50 (by decide)) (wt 51 (by decide))
    intro i
    simpa [Terminal.faces,core,add_assoc] using total i

end

end Maths.SixSpeciesClassification.DistinctBoundary
