import Maths.LotkaVolterraObstructions.StrongHosts
import Maths.LotkaVolterra.ForwardSolutions

namespace RelayChain.Obstructions
open Filter

/-- The bounded trajectory chosen by the original theorem agrees at every
nonnegative time with every solution starting at the same point. -/
theorem qualitative_iff_common (P : Pattern) :
    QualitativelyPermanent P ↔ Maths.LotkaVolterra.QualitativelyPermanent P.matrix := by
  constructor
  · rintro h B signs r ⟨a,ha,eq⟩
    obtain ⟨lo,hi,pos,orbits⟩ := h B (fun i j => (signs i j).symm) r a ha eq
    obtain ⟨l,u,hl,hu,box⟩ := Maths.LotkaVolterra.common_box lo hi pos
    refine ⟨?_,l,u,hl,hu,?_⟩
    · intro z hz
      obtain ⟨x,x0,sol,_⟩ := orbits z hz
      exact ⟨x,x0,sol,fun _ ht i => Maths.LotkaVolterra.solution_positive sol (x0 ▸ hz) ht i⟩
    · intro y hy sol
      obtain ⟨x,x0,xsol,bound⟩ := orbits (y 0) hy
      filter_upwards [eventually_ge_atTop (0:ℝ), bound] with t ht bt i
      rw [← Positive.forward_unique xsol sol x0 ht]
      exact ⟨(box i).1.trans (bt i).1, (bt i).2.trans (box i).2⟩
  · intro h B signs r a ha eq
    obtain ⟨exists_sol,l,u,hl,_,bound⟩ := h B (fun i j => (signs i j).symm) r ⟨a,ha,eq⟩
    refine ⟨fun _ => l,fun _ => u,fun _ => hl,fun z hz => ?_⟩
    obtain ⟨x,x0,sol,_⟩ := exists_sol z hz
    exact ⟨x,x0,sol,bound x (x0 ▸ hz) sol⟩

theorem no_bounded_strong_obstructions_common (k : ℕ) :
    ¬ ∃ forbidden : Set Pattern, (∀ P ∈ forbidden, Fintype.card P.V ≤ k) ∧
      ∀ H, StronglyConnected H → Admissible H →
        (Maths.LotkaVolterra.QualitativelyPermanent H.matrix ↔ ∀ P ∈ forbidden, ¬ Embeds P H) := by
  rintro ⟨F,size,rule⟩
  exact no_bounded_strong_obstructions k ⟨F,size,fun H sc adm =>
    (qualitative_iff_common H).trans (rule H sc adm)⟩

end RelayChain.Obstructions
