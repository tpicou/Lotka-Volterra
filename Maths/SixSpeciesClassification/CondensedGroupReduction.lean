import Maths.SixSpeciesClassification.CondensedGroupApplication
import Maths.SixSpeciesClassification.CondensedGroupCheck

/-! From failure to a contradiction on one of the indexed rings.
The finite arithmetic premise is kept separate from the graph data. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample CondensedFacetTransport ProfileAUVWMixtures

def readIndex {m : Nat} [NeZero m] (code i : Nat) : Fin m :=
  Fin.ofNat m ((code >>> (3*i)) % 8)

/-- The third field packs the species in directed order using 3 bits each.
The second field is the ring length. -/
def Provides (key : RingKey) : Prop :=
  ∀ (n : Nat) [NeZero n], key.2.1 = n →
    ∀ row : Fin n ↪ Fin 6, (∀ i, row i = readIndex key.2.2 i.val) →
    (∀ t, t ≠ finRotate n t) →
    ∀ (σ : Equiv.Perm (Fin 6)) (B : Interaction),
      Realizes key.1.1 key.1.2 (relabel σ B) →
      PrincipalGrowth.PrincipalPositive 6 (Matrix.of (-B)) →
      RingEstimate row (finRotate n) (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j))

theorem exclude_grouping {e : Entry} {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r q : State}
    {d : Record} (signs : Realizes e.key.1 e.key.2 (relabel σ B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0)
    (g : Grouping) (good : Grouping.valid d g = true) (estimate : Provides (g.key e)) : False := by
  have applyPlan {n : Nat} [NeZero n] (p : Plan n) (ok : p.valid d = true)
      (cert : Provides (e.key,n,p.cycle)) : False := by
    have hp := p.checked d ok
    let row : Fin n ↪ Fin 6 := ⟨p.row,hp.inj⟩
    have bounds := cert n rfl row (fun _ => rfl) hp.moves σ B signs principal
    have mass (i : Fin n) := forced agree _ _ (hp.leaders i).2.2.2
    refine grouped_local_mixture_excludes σ B r q d hq eq principal agree v zero
      row (finRotate n) hp.moves bounds p.group (p.leader p.anchor) (mass p.anchor)
      hp.source hp.target ?_ hp.rest
    intro i
    exact ⟨p.leader i,(hp.leaders i).1,mass i,(hp.leaders i).2.1,(hp.leaders i).2.2.1⟩
  cases g with
  | triangle p => exact applyPlan p good estimate
  | quadrangle p => exact applyPlan p good estimate

theorem ecological_of_rings {es : List Entry} {plans : List (List Grouping)} {qs : List RingKey}
    (facets : CondensedCatalogue.Verified CondensedCatalogue.keys)
    (indexed : es.map Entry.key = CondensedCatalogue.keys)
    (flows : ∀ e ∈ es, ∀ (σ : Equiv.Perm (Fin 6)) (B : Interaction),
      Realizes e.key.1 e.key.2 (relabel σ B) → ∀ r, HasPositiveEquilibrium B r → ReturnFlow e σ B r)
    (collapse : ∀ e ∈ es, ∀ σ, ∀ d ∈ e.records, envelope e σ d = scope σ d)
    (checked : groupCheck es plans qs = true) (certificates : ∀ k ∈ qs, Provides k)
    (A : Interaction) (member : CondensedCatalogue.Member A) : EcologicalPermanence A := by
  classical
  obtain ⟨k,hk,σ,matchA⟩ := member
  rw [← indexed] at hk
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hk
  have transport (B : Interaction) (hs : SameSigns B A) :
      Realizes e.key.1 e.key.2 (relabel σ B) := by
    intro i j
    have h := hs (σ i) (σ j)
    refine ⟨?_,fun h₁ => h.2.mpr ((matchA i j).2.1 h₁),fun h₂ => h.1.mpr ((matchA i j).2.2 h₂)⟩
    intro absent
    have z : A (σ i) (σ j) = 0 := (matchA i j).1 absent
    rw [z] at h
    exact le_antisymm (le_of_not_gt (mt h.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt h.1.mp (lt_irrefl _)))
  refine ⟨?_,fun B hs r eq => (flows e mem σ B (transport B hs) r eq).global_positive⟩
  intro B hs r equilibrium
  have signs := transport B hs
  have flow := flows e mem σ B signs r equilibrium
  have m : CondensedCatalogue.Member B := ⟨e.key,by rw [← indexed]; exact List.mem_map_of_mem mem,σ,signs⟩
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨hn,ha,_⟩ := facets.facts m r q hq eq
  by_contra bad
  obtain ⟨d,hd,agr,v,zero⟩ := failure_local_mixture hn ha ⟨q,hq,eq⟩ flow (collapse e mem σ) bad
  obtain ⟨g,hg,hkey⟩ := plan_for_record checked mem hd
  exact exclude_grouping (e := e) (σ := σ) (B := B) signs hq eq
    (principal_of_admissible hn ha) agr v zero g hg (certificates _ hkey)

end Maths.SixSpeciesClassification.CondensedReturns
