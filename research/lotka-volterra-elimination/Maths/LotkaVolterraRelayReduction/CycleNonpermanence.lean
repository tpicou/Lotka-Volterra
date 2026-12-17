import Maths.LotkaVolterraRelayReduction.Catalogue
import Maths.LotkaVolterra.Permanence

namespace Maths.LotkaVolterraRelayReduction.CertifiedCycle.Geometry
open Set Filter Topology
variable {n m k : ℕ} [NeZero n] [NeZero k]

/-- A full-dimensional basin of a cycle on proper faces contradicts the
common ecological permanence definition for the original coefficients. -/
theorem not_permanent_of_cycle {C : Packet n m k} {G : Geometry n k}
    (small : m < n) (cycle : G.Conclusion C) :
    ¬ Maths.LotkaVolterra.Permanent (fun i j => (C.A i j : ℝ)) (fun i => (C.r i : ℝ)) := by
  rintro ⟨orbit,l,u,hl,_,bounds⟩
  obtain ⟨⟨M⟩,result⟩ := cycle
  obtain ⟨p,_,e,_,support,_,_,_,_,_,V,_,⟨z,hz⟩,pos,attract,agree⟩ := result M
  let w : Space C G := ⟨z,fun i => (pos z hz i).1.le,fun i => (pos z hz i).2.le⟩
  let Z := {v : Space C G | ∃ i, v.val i = 0}
  have closed : IsClosed Z := by
    dsimp [Z]
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have boundary : closure (⋃ a, range (e a)) ⊆ Z := by
    apply closure_minimal _ closed
    rintro _ hv
    obtain ⟨a,t,rfl⟩ := mem_iUnion.mp hv
    have missing : ¬ Function.Surjective (C.face a).order := by
      intro sur
      have le := Fintype.card_le_of_surjective _ sur
      simp only [Fintype.card_fin] at le
      omega
    unfold Function.Surjective at missing
    push Not at missing
    obtain ⟨i,absent⟩ := missing
    exact ⟨i,le_antisymm (le_of_not_gt (fun h => by
      obtain ⟨j,eq⟩ := (support a t i).mp h
      exact absent j eq)) ((e a t).property.1 i)⟩
  let O := {v : Space C G | ∃ i, v.val i < l}
  have op : IsOpen O := by
    dsimp [O]
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have cover : closure (⋃ a, range (e a)) ⊆ O := by
    intro v hv
    obtain ⟨i,zero⟩ := boundary hv
    exact ⟨i,zero ▸ hl⟩
  obtain ⟨x,x0,sol,_⟩ := orbit z (fun i => (pos z hz i).1)
  have ode : RelayChain.BoxFlow.ForwardSolution (G.ambient C).field x :=
    fun t ht => hasDerivAt_pi.mpr (sol t ht)
  obtain ⟨t,ht,bt,hit⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((bounds x (x0 ▸ fun i => (pos z hz i).1) sol).and (attract O op cover))).exists
  obtain ⟨i,low⟩ := hit w hz
  have eq := congrFun (agree w hz x ode x0 t ht) i
  exact (bt i).1.not_gt (eq.symm ▸ low)

end Maths.LotkaVolterraRelayReduction.CertifiedCycle.Geometry
