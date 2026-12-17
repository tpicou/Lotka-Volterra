import Maths.SixSpeciesClassification.CondensedReturnSemantics
import Maths.SixSpeciesClassification.CondensedBoundaryFlow

/-! Translate the marked-edge argument to the actual flow. The permutation
sends catalogue labels to the given species. Scaling by the positive
equilibrium is used only to evaluate the complementary coordinates. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAUVWMixtures ProfileAFormalFaces FamilyFaceGeometry
  CondensedFacetTransport ProfileACompensationRules
  ProfileAAmbientResidentCores CondensedResidentCores
open ProfileARowCertificates (maskFace)
open CompactBoxFlow (Box)
open Set Filter Topology Relation
noncomputable section

def encode (σ : Equiv.Perm (Fin 6)) : Equiv.Perm Mask :=
  cell.trans (σ.symm.finsetCongr.trans cell.symm)

theorem mem_display (σ : Equiv.Perm (Fin 6)) (s : Mask) (i : Fin 6) :
    σ i ∈ cell ((encode σ).symm s) ↔ resident s i = true := by
  simp [encode,Equiv.finsetCongr_symm]
  exact cell_mem ..

/-- Evaluate tests on all formal faces in the original parameters, including
faces not visited by the orbit. -/
def positive (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (s : Mask) (i : Fin 6) : Prop :=
  0 < formalRate B r (cell ((encode σ).symm s)) (σ i)

structure Display (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (p : Normalized) : Prop where
  good : Good p
  realized : ∀ s, Physical B r ((encode σ).symm s).val → physical p s
  missing : ∀ s i, resident s i = false → (positive σ B r s i ↔ 0 < coordAt p s i)

theorem display {a b : Nat} (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State)
    (h : Realizes a b (relabel σ B))
    (test : GraphDecision.cycleAccepts (signed a b) = true)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (q : State) (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0) :
    ∃ p : Normalized, Realizes a b (matrix p) ∧ Display σ B r p := by
  let p : Normalized := ⟨fun i j => B (σ i) (σ j) * q (σ j)⟩
  have signs : Realizes a b (matrix p) := by
    intro i j
    change ProfileACanonical.RealizesSign _ (relabel σ B i j * q (σ j))
    exact ⟨fun z => by rw [(h i j).1 z,zero_mul],fun pos => mul_pos ((h i j).2.1 pos) (hq _),
      fun neg => mul_neg_of_neg_of_pos ((h i j).2.2 neg) (hq _)⟩
  have good : Good p := principal_of_admissible (diagonal signs) (admissible signs test)
  let y (x : State) : State := fun i => x (σ i) / q (σ i)
  have rates (x : State) (i : Fin 6) :
      perCapita (matrix p) (intrinsic p) (y x) i = perCapita B r x (σ i) := by
    have e : intrinsic p i = r (σ i) := by
      change -(∑ j, B (σ i) (σ j) * q (σ j)) = r (σ i)
      rw [Equiv.sum_comp σ (fun j => B (σ i) j * q j)]
      exact (eq_neg_of_add_eq_zero_left (eq (σ i))).symm
    unfold perCapita
    rw [e,← Equiv.sum_comp σ (fun j => B (σ i) j * x j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change B (σ i) (σ j) * q (σ j) * (x (σ j) / q (σ j)) = _
    rw [mul_assoc,mul_div_cancel₀ _ (hq _).ne']
  have face (s : Mask) : y (formalFace B r (cell ((encode σ).symm s))) =
      formalFace (matrix p) (intrinsic p) (cell s) := by
    apply formalFace_unique_of_principal _ _ (FamilyFaceGeometry.principal p good)
    · intro i hi
      dsimp only [y]
      rw [formalFace_absent _ _ _ _
        (mt (mem_display σ s i).mp (mt (cell_mem s i).mpr hi)),zero_div]
    · intro i hi
      exact (rates _ i).trans (formalFace_resident_of_principal B r principal _ _
        ((mem_display σ s i).mpr ((cell_mem s i).mp hi)))
  refine ⟨p,signs,good,?_,?_⟩
  · intro s phys i hi
    have hpop := population_eq p good s i
    rw [ite_eq_left hi] at hpop
    rw [← hpop]
    change 0 < formalFace (matrix p) (intrinsic p) (cell s) i
    rw [← face]
    exact div_pos (phys _ ((mem_display σ s i).mpr hi)) (hq _)
  · intro s i absent
    have same : formalRate B r (cell ((encode σ).symm s)) (σ i) = coordAt p s i := by
      change perCapita B r (formalFace B r (cell ((encode σ).symm s))) (σ i) = _
      rw [← rates,face]
      change formalRate (matrix p) (intrinsic p) (maskFace s.val) i = _
      rw [rate_eq p good]
      simp [rate,absent]
    exact iff_of_eq (congrArg (0 < ·) same)

def Coverage (rs : List Record) (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State)
    (edge : Mask → Mask → Prop) : Prop :=
  ∀ s t, edge s t → ReflTransGen edge t s →
    ∃ d ∈ rs, d.contains (encode σ s) ∧ d.contains (encode σ t) ∧ d.agrees (positive σ B r)

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}
  {D : Data B r U model} {L : Set (Box U)}

private theorem physical_source {a b : Mask} (h : connection D L a b) :
    Physical B r a.val := by
  obtain ⟨_,_,p,_,_,_,_,past,_⟩ := h
  suffices h : (D a).carrier.Nonempty from ((D a).nonempty_iff.mp h).2
  by_contra empty
  have small : (∅ : Set (Box U)) ∈ 𝓝ˢ (D a).carrier :=
    isOpen_empty.mem_nhdsSet.mpr (fun x hx => (empty ⟨x,hx⟩).elim)
  obtain ⟨t,ht⟩ := (past.eventually (show ∀ᶠ z in 𝓝ˢ (D a).carrier, z ∈ (∅ : Set (Box U)) from small)).exists
  exact ht

private theorem proper_union (σ : Equiv.Perm (Fin 6)) (s t : Mask)
    (h : ∃ i, i ∉ cell ((encode σ).symm s) ∧ i ∉ cell ((encode σ).symm t)) :
    s.val ||| t.val ≠ 63 := by
  obtain ⟨i,hs,ht⟩ := h
  obtain ⟨j,rfl⟩ := σ.surjective i
  have h₁ := mt (mem_display σ s j).mpr hs
  have h₂ := mt (mem_display σ t j).mpr ht
  have all : ∀ k : Fin 6, Nat.testBit 63 k.val = true := by decide
  intro same
  have hit := all j
  rw [← same,Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim h₁ h₂

/-- Take all edges lying on any finite closed walk. The walk may repeat
vertices and may pass between facets. A single selected edge is arbitrary. -/
theorem actual_coverage {a b : Nat} {rs : List Record} {σ : Equiv.Perm (Fin 6)}
    {p : Normalized} (d : Display σ B r p) (signs : Realizes a b (matrix p))
    (checked : Refuted a b rs) (rates : EndpointRates D)
    (boundary : ∀ x ∈ L, ∃ i, x.val i = 0) :
    Coverage rs σ B r (connection D L) := by
  intro u v uv vu
  let e := encode σ
  let R := connection D L
  let active (s : Mask) := TransGen R (e.symm s) (e.symm s)
  let link (s t : Mask) := R (e.symm s) (e.symm t) ∧ ReflTransGen R (e.symm t) (e.symm s)
  have next (s) (hs : active s) : ∃ t, link s t := by
    obtain ⟨t,f,bk⟩ := TransGen.head'_iff.mp hs
    exact ⟨e t,by simpa only [link,Equiv.symm_apply_apply] using And.intro f bk⟩
  have prev (s) (hs : active s) : ∃ t, link t s := by
    obtain ⟨t,bk,f⟩ := TransGen.tail'_iff.mp hs
    exact ⟨e t,by simpa only [link,Equiv.symm_apply_apply] using And.intro f bk⟩
  have common (s t) (h : link s t) : s.val ||| t.val ≠ 63 :=
    proper_union σ s t (rates.connection_signs boundary h.1).1
  have bounded (s) (hs : active s) : s.val < 63 := by
    obtain ⟨t,ht⟩ := next s hs
    by_contra! large
    have full : s.val = 63 := by omega
    have all : ∀ j : Fin 64, 63 ||| j.val = 63 := by decide
    exact common s t ht (by rw [full]; exact all t)
  have gain (s t) (h : link s t) (i) (ht : resident t i = true) (hs : resident s i = false) :
      0 < coordAt p s i := by
    apply (d.missing s i hs).mp
    exact (rates.connection_signs boundary h.1).2.1 (σ i) ((mem_display σ t i).mpr ht)
      (fun h => Bool.false_ne_true (hs.symm.trans ((mem_display σ s i).mp h)))
  have loss (s t) (h : link s t) (i) (hs : resident s i = true) (ht : resident t i = false) :
      coordAt p t i ≤ 0 := by
    have le := (rates.connection_signs boundary h.1).2.2 (σ i) ((mem_display σ s i).mpr hs)
      (fun h => Bool.false_ne_true (ht.symm.trans ((mem_display σ t i).mp h)))
    exact le_of_not_gt fun gt => le.not_gt ((d.missing t i ht).mpr gt)
  let g : Circuit p := {
    active := active
    edge := link
    source := e u
    target := e v
    picked := by simpa only [link,Equiv.symm_apply_apply] using And.intro uv vu
    bounded := bounded
    realized := fun s hs => d.realized s (physical_source (next s hs).choose_spec.1)
    outgoing := next
    incoming := prev
    ends := fun s t h => ⟨TransGen.head'_iff.mpr ⟨_,h.1,h.2⟩, TransGen.tail'_iff.mpr ⟨_,h.2,h.1⟩,
      fun same => h.1.1 (congrArg e.symm same)⟩
    common := common
    gain := gain
    loss := loss }
  obtain ⟨rec',mem,src,dst,agrees⟩ := g.covered rs d.good signs checked
  refine ⟨rec',mem,src,dst,?_⟩
  intro s i absent
  rw [d.missing s i absent]
  exact agrees s i absent

end
end Maths.SixSpeciesClassification.CondensedReturns
