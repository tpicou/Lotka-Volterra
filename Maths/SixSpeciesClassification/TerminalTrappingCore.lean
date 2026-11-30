import Maths.SixSpeciesClassification.CompactTrappingAttractor

/-! A compact resident set with no nonresident backward orbit confined to
an isolating neighborhood has a genuine attracting trapping neighborhood.
This is a topological construction; endpoint classification is not assumed
to follow from invariant-measure coverage. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.TerminalTrappingCore
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [TopologicalSpace X] [T2Space X] in
private theorem reverse_iterate (f g : X → X) (inverse : LeftInverse g f)
    (x : X) (n k : ℕ) (hk : k ≤ n) :
    g^[k] (f^[n] x) = f^[n-k] x := by
  have hn : n = k+(n-k) := by omega
  conv_lhs => rw [hn,iterate_add_apply]
  exact inverse.iterate k _

/-- An actual neighborhood, compact forward-invariant core, and strict
trapping iterate are obtained from the backward confinement condition.
The resulting nested-image attractor is exactly the given resident set. -/
theorem exists_core (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (inverse : LeftInverse g f) {C M : Set X}
    (hC : IsCompact C) (hMC : M ⊆ interior C) (hM : f '' M = M)
    (past : ∀ x, (∀ n : ℕ, g^[n] x ∈ C) → x ∈ M) :
    ∃ K : Set X, IsCompact K ∧ M ⊆ interior K ∧ K ⊆ C ∧ MapsTo f K K ∧
      CompactTrappingAttractor.attractor f K = M ∧
      ∃ N : ℕ, 0 < N ∧ (f^[N]) '' K ⊆ interior K := by
  classical
  let D := fun n : ℕ => {x : X | ∀ k ≤ n, g^[k] x ∈ C}
  have Dclosed (n : ℕ) : IsClosed (D n) := by
    convert isClosed_iInter (fun k : ℕ => isClosed_iInter (fun _ : k ≤ n =>
      hC.isClosed.preimage (hg.iterate k))) using 1
    ext x
    simp [D]
  have DC (n : ℕ) : D n ⊆ C := by
    intro x hx
    simpa using hx 0 (Nat.zero_le n)
  have Dc (n : ℕ) : IsCompact (D n) := hC.of_isClosed_subset (Dclosed n) (DC n)
  have Ddec (n : ℕ) : D (n+1) ⊆ D n := fun _ hx k hk => hx k (by omega)
  let O := f ⁻¹' interior C
  have hO : IsOpen O := isOpen_interior.preimage hf
  have intersection : (⋂ n : ℕ, D n) ⊆ O := by
    intro x hx
    have hxM : x ∈ M := past x (fun n => mem_iInter.mp hx n n le_rfl)
    exact hMC (hM ▸ mem_image_of_mem f hxM)
  have finite_window : ∃ n, D n ⊆ O := by
    let E := fun n : ℕ => D n ∩ Oᶜ
    have Ec (n : ℕ) : IsCompact (E n) := (Dc n).inter_right hO.isClosed_compl
    by_contra! h
    have En (n : ℕ) : (E n).Nonempty := by
      obtain ⟨x,hx,hno⟩ := Set.not_subset.mp (h n)
      exact ⟨x,hx,hno⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      E (fun n _ hx => ⟨Ddec n hx.1,hx.2⟩) En (Ec 0) (fun n => (Ec n).isClosed)
    exact (mem_iInter.mp hx 0).2 (intersection (mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)))
  obtain ⟨n,hn⟩ := finite_window
  let K := {x : X | ∀ k ≤ n, f^[k] x ∈ C}
  have Kclosed : IsClosed K := by
    convert isClosed_iInter (fun k : ℕ => isClosed_iInter (fun _ : k ≤ n =>
      hC.isClosed.preimage (hf.iterate k))) using 1
    ext x
    simp [K]
  have KC : K ⊆ C := fun x hx => by simpa using hx 0 (Nat.zero_le n)
  have Kc : IsCompact K := hC.of_isClosed_subset Kclosed KC
  have MK : M ⊆ interior K := by
    let V := ⋂ k : Fin (n+1), (f^[k.val]) ⁻¹' interior C
    have Vo : IsOpen V := isOpen_iInter_of_finite (fun k => isOpen_interior.preimage (hf.iterate k.val))
    have VK : V ⊆ K := by
      intro x hx k hk
      exact interior_subset (mem_iInter.mp hx ⟨k,by omega⟩)
    intro x hx
    apply interior_mono VK
    rw [Vo.interior_eq]
    apply mem_iInter.mpr
    intro k
    apply hMC
    have keepM : MapsTo f M M := fun _ hz => hM ▸ mem_image_of_mem f hz
    exact keepM.iterate k.val hx
  have keep : MapsTo f K K := by
    intro x hx k hk
    rw [← iterate_succ_apply]
    by_cases hs : k+1 ≤ n
    · exact hx (k+1) hs
    · have hkn : k = n := by omega
      subst k
      have hDn : f^[n] x ∈ D n := by
        intro j hj
        rw [reverse_iterate f g inverse x n j hj]
        exact hx (n-j) (by omega)
      have hnext := interior_subset (hn hDn)
      simpa only [O,mem_preimage,iterate_succ_apply'] using hnext
  have AM : CompactTrappingAttractor.attractor f K ⊆ M := by
    intro x hx
    apply past x
    intro m
    obtain ⟨y,hy,hxy⟩ := mem_iInter.mp hx m
    rw [← hxy,inverse.iterate m y]
    exact KC hy
  have MA : M ⊆ CompactTrappingAttractor.attractor f K :=
    CompactTrappingAttractor.maximal f (fun _ hx => interior_subset (MK hx)) hM
  have eqM := Set.Subset.antisymm AM MA
  have eventual := CompactTrappingAttractor.attracts_core f hf Kc keep isOpen_interior
    (fun x hx => MK (AM hx))
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual
  exact ⟨K,Kc,MK,KC,keep,eqM,N+1,by omega,hN (N+1) (by omega)⟩

end
end Maths.SixSpeciesClassification.TerminalTrappingCore
