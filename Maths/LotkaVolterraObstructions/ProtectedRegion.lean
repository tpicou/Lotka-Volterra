import Maths.LotkaVolterraObstructions.RegionBox
import Maths.LotkaVolterraObstructions.RepellerAlgebra

/-! Two compact invariant cuts exclude the lower-dimensional boundary faces on
which the transverse rate certificate can have a positive sign. -/
namespace RelayChain.Barriers
open Family Filter Set Topology
noncomputable section
variable {m : ℕ}

private def R (z : Orthant m) : ℝ := z.val (.inl 1) + z.val (.inl 2)
private def S (z : Orthant m) : ℝ := z.val (.inl 2) + z.val (.inl 3) + z.val (.inl 4)

private theorem one_nonneg (z : Orthant m) : 0 ≤ numOne z.val ∧ 0 ≤ denOne z.val :=
  ⟨add_nonneg (z.2 _) (mul_nonneg (z.2 _) (z.2 _)), sq_nonneg _⟩

private theorem two_nonneg (z : Orthant m) : 0 ≤ numTwo z.val ∧ 0 ≤ denTwo z.val :=
  ⟨add_nonneg (add_nonneg (mul_nonneg (pow_nonneg (z.2 _) _) (pow_nonneg (z.2 _) _))
    (mul_nonneg (mul_nonneg (z.2 _) (pow_nonneg (z.2 _) _)) (z.2 _)))
    (mul_nonneg (mul_nonneg (z.2 _) (Finset.prod_nonneg fun j _ => z.2 (.inr j)))
      (pow_nonneg (z.2 _) _)), mul_nonneg (pow_nonneg (z.2 _) _) (z.2 _)⟩

private theorem one_zero (z : Orthant m) (ha : 0 < z.val (.inl 0)) :
    numOne z.val = 0 ↔ R z = 0 := by
  have b := z.2 (.inl 1)
  have c := z.2 (.inl 2)
  constructor
  · intro h
    obtain ⟨hb,hc⟩ := (add_eq_zero_iff_of_nonneg b (mul_nonneg ha.le c)).mp h
    simp [R,hb,(mul_eq_zero.mp hc).resolve_left ha.ne']
  · intro h
    obtain ⟨hb,hc⟩ := (add_eq_zero_iff_of_nonneg b c).mp h
    simp [numOne,hb,hc]

private theorem two_zero (z : Orthant m) (ha : 0 < z.val (.inl 0))
    (hrelay : ∀ j : Fin m, 0 < z.val (.inr j)) (hR : 0 < R z) :
    numTwo z.val = 0 ↔ S z = 0 := by
  let a := z.val (.inl 0)
  let b := z.val (.inl 1)
  let c := z.val (.inl 2)
  let v := z.val (.inl 3)
  let e := z.val (.inl 4)
  let p := ∏ j : Fin m, z.val (.inr j)
  have a0 : 0 < a := ha
  have b0 : 0 ≤ b := z.2 _
  have c0 : 0 ≤ c := z.2 _
  have v0 : 0 ≤ v := z.2 _
  have e0 : 0 ≤ e := z.2 _
  have p0 : 0 < p := Finset.prod_pos fun j _ => hrelay j
  change c^4*a^4+v*a^6*b+e*p*b^4 = 0 ↔ c+v+e=0
  change 0 < b+c at hR
  constructor
  · intro h
    have h₁ : 0 ≤ c^4*a^4 := by positivity
    have h₂ : 0 ≤ v*a^6*b := by positivity
    have h₃ : 0 ≤ e*p*b^4 := by positivity
    have ce : c = 0 := by
      apply le_antisymm _ c0
      by_contra! hc
      have : 0 < c^4*a^4 := by positivity
      linarith
    have bp : 0 < b := by linarith
    have ve : v = 0 := by
      apply le_antisymm _ v0
      by_contra! hv
      have : 0 < v*a^6*b := by positivity
      linarith
    have ee : e = 0 := by
      apply le_antisymm _ e0
      by_contra! he
      have : 0 < e*p*b^4 := by positivity
      linarith
    simp [ce,ve,ee]
  · intro h
    have : c=0 := by linarith
    have : v=0 := by linarith
    have : e=0 := by linarith
    simp_all

/-- Impose both polynomial cuts on a compact invariant set with positive
first species and relays. -/
theorem protect_interior {K : Set (Orthant m)} {a : Orthant m}
    (hK : IsCompact K) (hi : Invariant K) (ha : a ∈ interior K)
    (hz : ∀ z ∈ K, 0 < z.val (.inl 0) ∧ ∀ j : Fin m, 0 < z.val (.inr j))
    (h1 : 0 < numOne a.val) (h2 : 0 < numTwo a.val) :
    ∃ L : Set (Orthant m), IsCompact L ∧ Invariant L ∧ a ∈ interior L ∧
      ∀ z ∈ L, 0 < z.val (.inl 0) ∧ (∀ j : Fin m, 0 < z.val (.inr j)) ∧
      0 < z.val (.inl 1) + z.val (.inl 2) ∧
      0 < z.val (.inl 2) + z.val (.inl 3) + z.val (.inl 4) := by
  let O₁ := {z : Orthant m | R z < 1/8}
  let O₂ := {z : Orthant m | S z < 1/100}
  have cr (i : Species m) : Continuous (fun z : Orthant m => z.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have op₁ : IsOpen O₁ := isOpen_lt ((cr _).add (cr _)) continuous_const
  have op₂ : IsOpen O₂ := isOpen_lt (((cr _).add (cr _)).add (cr _)) continuous_const
  obtain ⟨K₁,hc₁,hi₁,ha₁,sub₁,pos₁⟩ := protected_superlevel hK hi ha op₁
    numOne denOne differentiable_numOne differentiable_denOne (fun z _ => one_nonneg z)
    (by
      intro z h hzero
      have hp := (hz z h).1
      refine ⟨?_,pow_pos hp 2⟩
      change R z < 1/8
      rw [(one_zero z hp).mp hzero]
      norm_num) h1 (by
      intro x sol t ht z he _ ho d hu hu_eq
      apply crossing_one sol ht
      · rw [he]; exact z.2
      · rwa [he]
      · rwa [he]
      · rw [he]; exact ho)
  have hR (z) (h : z ∈ K₁) : 0 < R z := by
    apply lt_of_le_of_ne (add_nonneg (z.2 _) (z.2 _)) _
    intro he
    exact (pos₁ z h).ne' ((one_zero z (hz z (sub₁ h)).1).mpr he.symm)
  obtain ⟨K₂,hc₂,hi₂,ha₂,sub₂,pos₂⟩ := protected_superlevel hc₁ hi₁ ha₁ op₂
    numTwo denTwo differentiable_numTwo differentiable_denTwo (fun z _ => two_nonneg z)
    (by
      intro z h hzero
      obtain ⟨hfirst,hrelay⟩ := hz z (sub₁ h)
      have sz := (two_zero z hfirst hrelay (hR z h)).mp hzero
      have n (j : Fin 5) : 0 ≤ z.val (.inl j) := z.2 (.inl j)
      have c : z.val (.inl 2) = 0 := by
        change z.val (.inl 2)+z.val (.inl 3)+z.val (.inl 4)=0 at sz
        linarith only [sz, n 2, n 3, n 4]
      have bpos : 0 < z.val (.inl 1) := by simpa [R,c] using hR z h
      refine ⟨?_, mul_pos (pow_pos hfirst 6) bpos⟩
      change S z < 1/100
      rw [sz]; norm_num) h2 (by
      intro x sol t ht z he _ ho d hu hu_eq
      apply crossing_two sol ht
      · rw [he]; exact z.2
      · rwa [he]
      · rwa [he]
      · rw [he]; exact ho)
  refine ⟨K₂,hc₂,hi₂,ha₂,?_⟩
  intro z h
  obtain ⟨hfirst,hrelay⟩ := hz z (sub₁ (sub₂ h))
  refine ⟨hfirst,hrelay,hR z (sub₂ h),?_⟩
  apply lt_of_le_of_ne (add_nonneg (add_nonneg (z.2 _) (z.2 _)) (z.2 _)) _
  intro he
  exact (pos₂ z h).ne' ((two_zero z hfirst hrelay (hR z (sub₂ h))).mpr he.symm)

/-- A compact forward-invariant region containing a relative neighborhood of
node A and excluding every forbidden boundary face. -/
theorem protected_region (m : ℕ) :
    ∃ K : Set (Orthant m), IsCompact K ∧ Invariant K ∧ source m ∈ interior K ∧
      ∀ z ∈ K, 0 < z.val (.inl 0) ∧ (∀ j : Fin m, 0 < z.val (.inr j)) ∧
      0 < z.val (.inl 1) + z.val (.inl 2) ∧
      0 < z.val (.inl 2) + z.val (.inl 3) + z.val (.inl 4) := by
  obtain ⟨K,hc,hi,ha,hz⟩ := base_region m
  exact protect_interior hc hi ha hz (by norm_num [source,numOne,node,nodeCore,lift])
    (by norm_num [source,numTwo,node,nodeCore,lift])

end
end RelayChain.Barriers
#print axioms RelayChain.Barriers.protected_region
