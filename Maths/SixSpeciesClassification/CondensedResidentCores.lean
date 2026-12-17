import Maths.SixSpeciesClassification.ResidentFacetInduction
import Maths.SixSpeciesClassification.CompletePathSupport

/-! Boundary trajectories in the original Lotka–Volterra box.
The facet ordering is needed only on supports meeting that facet. -/
namespace Maths.SixSpeciesClassification.CondensedResidentCores
open Set Filter Topology Function
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileAProperGraphCommon
open CompactBoxFlow (Box)
noncomputable section

private theorem rank_of_sinks {ι : Type} [Fintype ι] (edge : ι → ι → Prop) (live : ι → Prop)
    (sink : ∀ S : Finset ι, S.Nonempty → (∀ i ∈ S, live i) → ∃ i ∈ S, ∀ j ∈ S, ¬ edge i j) :
    ∃ rank : ι → ℕ, ∀ i j, live i → live j → edge i j → rank i < rank j := by
  classical
  have ordered (S : Finset ι) (sub : ∀ i ∈ S, live i) :
      ∃ rank : ι → ℕ, ∀ i ∈ S, ∀ j ∈ S, edge i j → rank i < rank j := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : S.Nonempty
      · obtain ⟨s,hs,terminal⟩ := sink S h sub
        obtain ⟨old,lt⟩ := ih (S.erase s) (Finset.erase_ssubset hs)
          (fun i hi => sub i (Finset.mem_of_mem_erase hi))
        refine ⟨fun i => if i = s then Finset.univ.sup old + 1 else old i,?_⟩
        intro i hi j hj step
        have ne : i ≠ s := fun eq => terminal j hj (eq ▸ step)
        simp only [ne,ite_false]
        split
        · exact Nat.lt_succ_of_le (Finset.le_sup (f := old) (Finset.mem_univ i))
        · rename_i hj'
          exact lt i (Finset.mem_erase.mpr ⟨ne,hi⟩) j (Finset.mem_erase.mpr ⟨hj',hj⟩) step
      · exact ⟨fun _ => 0, fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨rank,hr⟩ := ordered (Finset.univ.filter live) fun _ hi => (Finset.mem_filter.mp hi).2
  exact ⟨rank,fun i j hi hj => hr i (by simp [hi]) j (by simp [hj])⟩

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}

def Endpoints (D : Data B r U model) : Prop :=
  ∀ path : ℝ → Box U, (∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u)) →
    (∃ i, (path 0).val i = 0) →
      ∃ a b : Fin 64, Tendsto path atBot (𝓝ˢ (D a).carrier) ∧
        Tendsto path atTop (𝓝ˢ (D b).carrier) ∧
        (a = b → path 0 ∈ (D a).carrier) ∧ (a ≠ b → WeakEdge B r a.val b.val)

/-- Existence of the cores, their two limits for every complete boundary path,
the equal-endpoint assertion and the growth signs for unequal endpoints. -/
theorem resident_endpoints (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sinks : FacetSinks B r) (hU : ∀ i, 0 < U i)
    (flow : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) :
    ∃ D : Data B r U flow, Endpoints D := by
  let ready := ResidentFacetInduction.available_of_facet_sinks B r U principal sinks hU flow
  let D : Data B r U flow := fun s =>
    Classical.choice (exists_core_of_available B r U hU flow s (ready s))
  let P := ProfileAAmbientConnections.Patch.of_data D ready
  refine ⟨D,?_⟩
  intro path complete boundary
  obtain ⟨a,b,past,future⟩ := ProfileABoundaryEndpoints.exists_endpoints_below B r U
    principal sinks flow P _ (fun s _ => ready s) path complete boundary (Nat.lt_succ_self _)
  exact ⟨a,b,past,future,ProfileAAmbientConnections.connection_of_patch
    B r U principal flow P path complete a b past future⟩

def facet (L : Set (Box U)) (i : Fin 6) : Set L := {x | x.val.val i = 0}

def cores (D : Data B r U model) (L : Set (Box U)) (a : Fin 64) : Set L :=
  Subtype.val ⁻¹' (D a).carrier

theorem facet_rank (sinks : FacetSinks B r) (D : Data B r U model) (L : Set (Box U))
    (k : Fin 6) : ∃ rank : Fin 64 → ℕ, ∀ i j, (cores D L i ∩ facet L k).Nonempty →
      (cores D L j ∩ facet L k).Nonempty → WeakEdge B r i.val j.val → rank i < rank j := by
  apply rank_of_sinks (fun i j : Fin 64 => WeakEdge B r i.val j.val)
    (fun i => (cores D L i ∩ facet L k).Nonempty)
  intro S nonempty live
  let active (n : Nat) := ∃ s : Fin 64, s.val = n ∧ s ∈ S
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨n,⟨s,rfl,hs⟩,terminal⟩ := sinks k active
    (by rintro n ⟨s,rfl,_⟩; exact s.isLt)
    (by
      rintro n ⟨s,rfl,hs⟩ present
      obtain ⟨z,hz,hk⟩ := live s hs
      have resident : k ∈ maskFace s.val := by simpa [maskFace] using present
      exact (ne_of_gt (((D s).exact_support (z := z.val) hz).1 k resident)) hk)
    ⟨x.val,x,rfl,hx⟩
    (by
      rintro n ⟨s,rfl,hs⟩
      obtain ⟨z,hz,_⟩ := live s hs
      exact ((D s).nonempty_iff.mp ⟨z.val,hz⟩).2)
  exact ⟨s,hs,fun t ht => terminal t.val ⟨t,rfl,ht⟩⟩

end
end Maths.SixSpeciesClassification.CondensedResidentCores
