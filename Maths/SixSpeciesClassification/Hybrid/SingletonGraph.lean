import Maths.SixSpeciesClassification.Hybrid.Prefix

/-! Remove a singleton coordinate from a marked strict invasion graph. In
the padded graph the singleton is always present. A collapsed edge can
only add that species, so at most one such edge needs to be skipped. -/
namespace Maths.SixSpeciesClassification.Hybrid.Singleton

/-- The finite target seen by the hybrid certificate. -/
def Witness (f : Face → Prop) (g : Face → Species → ℝ) : Prop :=
  ∃ P, Blocked f g P ∧ Marked f g P

private theorem new_member {S T : Face} {k i : Species}
    (ht : i ∈ insert k T) (hs : i ∉ insert k S) :
    i ≠ k ∧ i ∈ T ∧ i ∉ S := by
  have diff : i ≠ k := by
    rintro rfl
    exact hs (Finset.mem_insert_self _ _)
  exact ⟨diff,(Finset.mem_insert.mp ht).resolve_left diff,
    fun h => hs (Finset.mem_insert_of_mem h)⟩

/-- Suppose inserting k sends feasible supports above a blocked P
to feasible supports with identical rates on the other species.
Then any obstruction to the finite test transfers to the new graph.
No restriction is made on the feasibility of P or of its image. -/
theorem project {f f' : Face → Prop} {g g' : Face → Species → ℝ} {k : Species} {P : Face}
    (blocked : Blocked f g P) (marked : Marked f g P)
    (freeze : ∀ S, P ⊆ S → f S →
      f' (insert k S) ∧ ∀ i, i ≠ k → g' (insert k S) i = g S i)
    (invader : SubfaceInvader f' g') : Witness f' g' := by
  classical
  have sub (S : Face) (inc : P ⊆ S) : insert k P ⊆ insert k S := by
    intro i hi
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hi).imp_right (fun h => inc h))
  refine ⟨insert k P,?_,?_⟩
  · intro i missing
    have diff : i ≠ k := by
      rintro rfl
      exact missing (Finset.mem_insert_self _ _)
    obtain ⟨S,inc,absent,ok,loss⟩ := blocked i (fun h => missing (Finset.mem_insert_of_mem h))
    obtain ⟨valid,rate⟩ := freeze S inc ok
    exact ⟨insert k S,sub S inc,by simp [diff,absent],valid,by rw [rate i diff]; exact loss⟩
  obtain ⟨m,⟨S₀,live⟩,next⟩ := marked
  have data (S) (active : m S) :
      P ⊆ S ∧ f' (insert k S) ∧ ∀ i, i ≠ k → g' (insert k S) i = g S i := by
    obtain ⟨_,_,inc,ok,_⟩ := next S active
    exact ⟨inc,freeze S inc ok⟩
  let Step (X Y : Face) := (∃ i, i ∈ Y ∧ i ∉ X) ∧
    (∀ i, i ∈ Y → i ∉ X → 0 < g' X i) ∧
    (∀ i, i ∈ X → i ∉ Y → g' Y i ≤ 0)
  have step (S T) (ms : m S) (mt : m T) (edge : Edge f g S T)
      (diff : insert k S ≠ insert k T) : Step (insert k S) (insert k T) := by
    obtain ⟨_,fs,gs⟩ := data S ms
    obtain ⟨_,ft,gt⟩ := data T mt
    obtain ⟨_,_,_,_,_,enter,leave⟩ := edge
    have losses (i) (hs : i ∈ insert k S) (ht : i ∉ insert k T) :
        g' (insert k T) i ≤ 0 := by
      obtain ⟨ne,mem,absent⟩ := new_member hs ht
      rw [gt i ne]
      exact leave i mem absent
    refine ⟨?_,?_,losses⟩
    · by_contra none
      have subset : insert k T ⊆ insert k S := by
        intro i hi
        by_contra absent
        exact none ⟨i,hi,absent⟩
      obtain ⟨i,mem,absent,gain⟩ := invader _ _ fs ft
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset,Ne.symm diff⟩)
      exact (losses i mem absent).not_gt gain
    · intro i ht hs
      obtain ⟨ne,mem,absent⟩ := new_member ht hs
      rw [gs i ne]
      exact enter i mem absent
  have outgoing (S) (ms : m S) : ∃ T, m T ∧ Step (insert k S) (insert k T) := by
    obtain ⟨_,_,_,_,T,mt,⟨i,hi,hout⟩,st⟩ := next S ms
    by_cases collapsed : insert k S = insert k T
    · have eq : i = k :=
        (Finset.mem_insert.mp (show i ∈ insert k S by
          rw [collapsed]; exact Finset.mem_insert_of_mem hi)).resolve_right hout
      have inside : k ∈ T := eq ▸ hi
      obtain ⟨_,_,_,_,U,mu,⟨j,hj,hout'⟩,tu⟩ := next T mt
      have diff : insert k T ≠ insert k U := by
        intro same
        have mem : j ∈ insert k T := same.symm ▸ Finset.mem_insert_of_mem hj
        rcases Finset.mem_insert.mp mem with rfl | present
        · exact hout' inside
        · exact hout' present
      refine ⟨U,mu,?_⟩
      rw [collapsed]
      exact step T U mt mu tu diff
    · exact ⟨T,mt,step S T ms mt st collapsed⟩
  have proper (S) (ms : m S) : insert k S ≠ Finset.univ := by
    obtain ⟨_,_,⟨i,_,missing⟩,_⟩ := outgoing S ms
    intro full
    exact missing (full.symm ▸ Finset.mem_univ i)
  refine ⟨fun X => ∃ S, m S ∧ insert k S = X,⟨_,S₀,live,rfl⟩,?_⟩
  rintro _ ⟨S,ms,rfl⟩
  obtain ⟨inc,fs,_⟩ := data S ms
  obtain ⟨T,mt,⟨i,hi,hout⟩,enter,leave⟩ := outgoing S ms
  have different : insert k S ≠ insert k T := fun e => hout (e.symm ▸ hi)
  have nonempty : insert k S ≠ ∅ := by
    intro e
    exact Finset.notMem_empty k (e ▸ Finset.mem_insert_self k S)
  exact ⟨nonempty,proper S ms,sub S inc,fs,insert k T,⟨T,mt,rfl⟩,⟨i,hi,hout⟩,
    different,fs,(data T mt).2.1,proper S ms,proper T mt,enter,leave⟩

open Lean Elab Command in
run_cmd do
  let axs ← Lean.collectAxioms ``project
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo s!"AUDIT { ``project }: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Singleton
