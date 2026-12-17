import Maths.SixSpeciesClassification.CondensedGroupReduction

/-! Three-bit group labels for longer rings. The support lists, peeling
orders, leaders, anchor and cycle use the existing plan format. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample CondensedFacetTransport ProfileAUVWMixtures

namespace Plan
variable {n : Nat} [NeZero n] (p : Plan n)

def wideGroup (s : Mask) : Fin n := readIndex p.assign s.val

/-- Finite version of the local hypotheses of
`grouped_local_mixture_excludes`. The auxiliary zero row uses the fixed
anchor leader, and each leader needs its own checked peeling order. -/
abbrev WideValid (d : Record) : Prop :=
  word p.vertices = d.scope ∧
  (∀ i j, p.row i = p.row j → i = j) ∧
  (∀ i, i ≠ finRotate n i) ∧
  (∀ s ∈ p.vertices, resident s (p.row (p.wideGroup s)) = false ∧
    (resident s (p.row (finRotate n (p.wideGroup s))) = true ∨
     high d s (p.row (finRotate n (p.wideGroup s))) = true)) ∧
  (∀ t, p.wideGroup (p.leader t) = t ∧
    resident (p.leader t) (p.row (finRotate n t)) = false ∧
    high d (p.leader t) (p.row (finRotate n t)) = true ∧
    forces d (p.leader t) (p.order t) = true) ∧
  ∀ t i, i ≠ p.row t → i ≠ p.row (finRotate n t) →
    (∀ s ∈ p.vertices, p.wideGroup s = t → resident s i = true) ∨
    (resident (p.leader p.anchor) i = true ∧
      ∀ s ∈ p.vertices, p.wideGroup s ≠ t → resident s i = true)

def checkWide (d : Record) : Bool :=
  word p.vertices == d.scope &&
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => p.row i != p.row j || i == j)) &&
  (List.finRange n).all (fun i => i != finRotate n i) &&
  p.vertices.all (fun s => !resident s (p.row (p.wideGroup s)) &&
    (resident s (p.row (finRotate n (p.wideGroup s))) ||
     high d s (p.row (finRotate n (p.wideGroup s))))) &&
  (List.finRange n).all (fun t => p.wideGroup (p.leader t) == t &&
    !resident (p.leader t) (p.row (finRotate n t)) &&
    high d (p.leader t) (p.row (finRotate n t)) && forces d (p.leader t) (p.order t)) &&
  (List.finRange n).all (fun t => (List.finRange 6).all fun i =>
    i == p.row t || i == p.row (finRotate n t) ||
    p.vertices.all (fun s => p.wideGroup s != t || resident s i) ||
    (resident (p.leader p.anchor) i &&
      p.vertices.all (fun s => p.wideGroup s == t || resident s i)))

theorem wide_valid (d : Record) (h : p.checkWide d = true) : p.WideValid d := by
  simp only [checkWide,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,
    Bool.not_eq_true',beq_iff_eq,bne_iff_ne,Bool.or_eq_true,true_implies] at h
  obtain ⟨⟨⟨⟨⟨scope,inj⟩,moves⟩,inside⟩,leaders⟩,rest⟩ := h
  refine ⟨scope,fun i j eq => (inj i j).resolve_left (not_not.mpr eq),moves,inside,?_,?_⟩
  · intro t
    obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := leaders t
    exact ⟨a,b,c,e⟩
  · intro t i a b
    have c := rest t i
    simp only [a,b,false_or] at c
    rcases c with same | ⟨hit,other⟩
    · exact Or.inl fun s hs e => (same s hs).resolve_left (not_not.mpr e)
    · exact Or.inr ⟨hit,fun s hs e => (other s hs).resolve_left e⟩

theorem exclude_wide {k : Nat × Nat} {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r q : State}
    {d : Record} (good : p.checkWide d = true) (estimate : Provides (k,n,p.cycle))
    (signs : Realizes k.1 k.2 (relabel σ B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0) : False := by
  obtain ⟨scope,inj,moves,inside,leaders,rest⟩ := p.wide_valid d good
  have mem (s) (h : d.contains s) : s ∈ p.vertices := by
    rw [← bit_word,scope]
    exact h
  let row : Fin n ↪ Fin 6 := ⟨p.row,fun {_ _} => inj _ _⟩
  have bounds := estimate n rfl row (fun _ => rfl) moves σ B signs principal
  have mass (t) := forced agree _ _ (leaders t).2.2.2
  refine grouped_local_mixture_excludes σ B r q d hq eq principal agree v zero
    row (finRotate n) moves bounds p.wideGroup (p.leader p.anchor) (mass p.anchor) ?_ ?_ ?_ ?_
  · rintro _ s rfl hs
    exact (inside s (mem s hs)).1
  · rintro _ s rfl hs
    exact (inside s (mem s hs)).2
  · intro i
    exact ⟨p.leader i,(leaders i).1,mass i,(leaders i).2.1,(leaders i).2.2.1⟩
  · intro t i hi hj
    rcases rest t i hi hj with same | ⟨aux,other⟩
    · exact Or.inl fun s e h => same s (mem s h) e
    · exact Or.inr ⟨aux,fun s e h => other s (mem s h) e⟩

end Plan
end Maths.SixSpeciesClassification.CondensedReturns
