import Maths.SixSpeciesClassification.Covariance
import Maths.SixSpeciesClassification.FamilyFaceGeometry

/-! Finite laws used by ordered-mixture exclusions. Every affine observation has
the same positive weights, including projections onto several interaction inputs. -/
namespace Maths.SixSpeciesClassification.OrderedMixtureLaw
open Maths.Counterexample
open ProfileAUVWMixtures (Mask)
noncomputable section

structure Law (nodes : List Mask) where
  mass : nodes.toFinset → ℝ
  positive : ∀ s, 0 < mass s
  total : ∑ s, mass s = 1
  point : Mask → State
  present : ∀ s ∈ nodes, ∀ i, s.val.testBit i.val = true → 0 < point s i
  absent : ∀ s i, s.val.testBit i.val = false → point s i = 0

namespace Law

variable {nodes : List Mask} (L : Law nodes)

def bar (i : Fin 6) : ℝ := ∑ s, L.mass s * L.point s.val i

/-- Node 64 denotes the mean. All other nodes used by the certificate are faces. -/
def atNode (s : Nat) (i : Fin 6) : ℝ :=
  if s = 64 then L.bar i else L.point (Fin.ofNat 64 s) i

theorem face_at (s : Mask) (i : Fin 6) : L.atNode s.val i = L.point s i := by
  simp [atNode,show s.val ≠ 64 by omega]

theorem positive_at (s : Mask) (hs : s ∈ nodes) (i : Fin 6) (inside : s.val.testBit i.val = true) :
    0 < L.atNode s.val i := by
  exact (L.face_at s i).symm ▸ L.present s hs i inside

theorem zero_at (s : Mask) (i : Fin 6) (outside : s.val.testBit i.val = false) :
    L.atNode s.val i = 0 := by
  exact (L.face_at s i).symm ▸ L.absent s i outside

theorem positive_bar (i : Fin 6) (hit : ∃ s ∈ nodes, s.val.testBit i.val = true) : 0 < L.atNode 64 i := by
  change 0 < ∑ s : nodes.toFinset, L.mass s * L.point s.val i
  apply Finset.sum_pos'
  · intro s _
    have hs := List.mem_toFinset.mp s.property
    rcases h : s.val.val.testBit i.val with _ | _
    · rw [L.absent s.val i h,mul_zero]
    · exact (mul_pos (L.positive s) (L.present s.val hs i h)).le
  · obtain ⟨s,hs,hi⟩ := hit
    exact ⟨⟨s,List.mem_toFinset.mpr hs⟩,Finset.mem_univ _,mul_pos (L.positive _) (L.present s hs i hi)⟩

/-- Projection of the common mean onto any row of coefficients straddles
the projection at the occupied nodes, with equality permitted throughout. -/
theorem straddles (c : State) :
    (∃ s ∈ nodes, (∑ j, c j * L.bar j) < ∑ j, c j * L.point s j) ↔
    ∃ s ∈ nodes, (∑ j, c j * L.point s j) < ∑ j, c j * L.bar j := by
  let f := fun s : nodes.toFinset => ∑ j, c j * L.point s.val j
  have eq : Covariance.mean L.mass f = ∑ j, c j * L.bar j := by
    simpa [f,bar,Covariance.mean] using
      (Covariance.mean_affine L.mass (fun j s => L.point s.val j) c 0 L.total)
  have bounds := Covariance.mean_straddles L.mass f L.total L.positive
  rw [eq] at bounds
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨t,ht⟩ := bounds.mp ⟨⟨s,List.mem_toFinset.mpr hs⟩,h⟩
    exact ⟨t.val,List.mem_toFinset.mp t.property,ht⟩
  · rintro ⟨s,hs,h⟩
    obtain ⟨t,ht⟩ := bounds.mpr ⟨⟨s,List.mem_toFinset.mpr hs⟩,h⟩
    exact ⟨t.val,List.mem_toFinset.mp t.property,ht⟩

theorem projection (c : State) :
    (∃ s ∈ nodes, (∑ j, c j * L.atNode 64 j) < ∑ j, c j * L.atNode s.val j) ↔
    ∃ s ∈ nodes, (∑ j, c j * L.atNode s.val j) < ∑ j, c j * L.atNode 64 j := by
  simpa only [face_at,show L.atNode 64 = L.bar from rfl] using L.straddles c

/-- A certificate can spell out the nonzero inputs of its linear observation. -/
theorem projected (f : Nat → ℝ) (c : State)
    (eval : ∀ n, (∑ j, c j * L.atNode n j) = f n) :
    (∃ s ∈ nodes, f 64 < f s.val) ↔ ∃ s ∈ nodes, f s.val < f 64 := by
  let rule (g : Nat → ℝ) : Prop := (∃ s ∈ nodes, g 64 < g s.val) ↔ ∃ s ∈ nodes, g s.val < g 64
  exact Eq.mp (congrArg rule (funext eval)) (L.projection c)

end Law
end
end Maths.SixSpeciesClassification.OrderedMixtureLaw
