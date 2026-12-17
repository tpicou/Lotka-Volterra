import Maths.SixSpeciesClassification.Hybrid.FourStar
import Maths.SixSpeciesClassification.Hybrid.Reducible

/-! Direct ordered invasion for every admissible matrix supported on at
most four coordinates, padded by independent logistic coordinates.
No finite pattern enumeration is used. -/
namespace Maths.SixSpeciesClassification.Hybrid.Four
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_resident_of_principal
  formalFace_unique_of_principal)
open Block (Supported Ordered FourOrdered)
noncomputable section

variable {B : Interaction} (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
include hn ha

/-- In either hub orientation, suppressing i forces a displacement of k.
The equation at k then forces the density of j above equilibrium, which
violates the equation at j. -/
theorem no_star (r q : State) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, perCapita B r q i = 0) {D : Face} (size : D.card ≤ 4)
    (supported : Supported B D) {i j l k : Species}
    (di : i ∈ D) (dj : j ∈ D) (dl : l ∈ D) (dk : k ∈ D)
    (ij : i ≠ j) (il : i ≠ l) (ik : i ≠ k) (jl : j ≠ l) (jk : j ≠ k) (lk : l ≠ k)
    (zero : B i j = 0) (early : B i l ≤ 0) (ji : 0 ≤ B j i) (later : 0 ≤ B j l)
    (hub : Hub B i j l k) (block : PairBlock B r D i j k) : False := by
  obtain ⟨S,shape,fs,loss⟩ := block
  let x := formalFace B r S
  have xi : x i = 0 := formalFace_absent B r S i (by simp [shape,di,ij,ik])
  have xl : x l = 0 := formalFace_absent B r S l (by simp [shape,dl,Ne.symm jl,lk])
  have casesD := four_set size di dj dl dk ij il ik jl jk lk
  have row (a) (da : a ∈ D) :
      perCapita B r x a = B a i * (-q i) +
        (B a j * (x j - q j) + (B a l * (-q l) + B a k * (x k - q k))) := by
    have h := diff_rates B r x q a
    rw [eq a,sub_zero] at h
    rw [← h,← Finset.sum_subset (Finset.subset_univ ({i,j,l,k} : Face))]
    · simp [ij,il,ik,jl,jk,lk,xi,xl]
    · intro u _ miss
      have out : u ∉ D := by
        intro du
        exact miss (by simpa only [Finset.mem_insert,Finset.mem_singleton] using casesD u du)
      have diff : a ≠ u := fun h => out (h ▸ da)
      have nz : B a u = 0 := by by_contra bad; exact out (supported a u diff bad).2
      rw [nz,zero_mul]
  have hj : perCapita B r x j = 0 :=
    formalFace_resident_of_principal B r (principal_of_admissible hn ha) S j (by simp [shape])
  have hk : perCapita B r x k = 0 :=
    formalFace_resident_of_principal B r (principal_of_admissible hn ha) S k (by simp [shape])
  change perCapita B r x i ≤ 0 at loss
  rw [row i di,zero,zero_mul] at loss
  rw [row j dj] at hj
  rw [row k dk] at hk
  have push : B i k * (x k - q k) < 0 := by
    linarith only [loss,mul_pos_of_neg_of_neg (hn i) (neg_neg_of_pos (hq i)),
      mul_nonneg_of_nonpos_of_nonpos early (neg_nonpos.mpr (hq l).le)]
  have finish (rise : 0 < x j - q j) (cost : B j k * (x k - q k) < 0) : False := by
    linarith only [hj,cost,mul_neg_of_neg_of_pos (hn j) rise,
      mul_nonpos_of_nonneg_of_nonpos ji (neg_nonpos.mpr (hq i).le),
      mul_nonpos_of_nonneg_of_nonpos later (neg_nonpos.mpr (hq l).le)]
  rcases hub with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩
  · have rise : 0 < x k - q k := lt_of_not_ge fun h =>
      push.not_ge (mul_nonneg_of_nonpos_of_nonpos a.le h)
    have inc : 0 < B k j * (x j - q j) := by
      linarith only [hk,mul_neg_of_neg_of_pos (hn k) rise,
        mul_neg_of_pos_of_neg c (neg_neg_of_pos (hq i)),
        mul_neg_of_pos_of_neg e (neg_neg_of_pos (hq l))]
    exact finish (lt_of_not_ge fun h => inc.not_ge (mul_nonpos_of_nonneg_of_nonpos d.le h))
      (mul_neg_of_neg_of_pos b rise)
  · have fall : x k - q k < 0 := lt_of_not_ge fun h => push.not_ge (mul_nonneg a.le h)
    have dec : B k j * (x j - q j) < 0 := by
      linarith only [hk,mul_pos_of_neg_of_neg (hn k) fall,
        mul_pos_of_neg_of_neg c (neg_neg_of_pos (hq i)),
        mul_pos_of_neg_of_neg e (neg_neg_of_pos (hq l))]
    exact finish (lt_of_not_ge fun h => dec.not_ge (mul_nonneg_of_nonpos_of_nonpos d.le h))
      (mul_neg_of_pos_of_neg b fall)

/-- A strict invader is available over every proper prefix. This includes
prefixes whose formal resident equations are infeasible. -/
theorem ordered (r q : State) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, perCapita B r q i = 0) {D : Face} (size : D.card ≤ 4)
    (supported : Supported B D) : Ordered B r := by
  intro P blocked
  by_contra proper
  have full : feasible B r Finset.univ := by
    have same := formalFace_unique_of_principal B r (principal_of_admissible hn ha)
      Finset.univ q (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => eq i)
    intro i _
    rw [← same]
    exact hq i
  have padded := padded_in_prefix hn r q hq eq supported blocked
  have sub : eligible B r P ⊆ D := by
    intro i hi
    by_contra outside
    exact ((mem_eligible B r P i).mp hi).1 (padded i outside)
  have ne : (eligible B r P).Nonempty := by
    obtain ⟨i,_,hi⟩ := eligible_in hn ha r P Finset.univ
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,proper⟩) full
    exact ⟨i,hi⟩
  obtain ⟨i,j,l,k,di,dj,dl,dk,ij,il,ik,jl,jk,lk,zero,early,ji,later,hub,block⟩ :=
    star hn ha size sub ne (suppressor hn ha r size supported full padded blocked)
  exact no_star hn ha r q hq eq size supported di dj dl dk ij il ik jl jk lk
    zero early ji later hub block

omit hn ha in
theorem four_ordered : FourOrdered := by
  intro A neg adm D _ size support C signs q hq
  have hc i := (signs i i).1.mpr (neg i)
  have sub : Embeds (graph C hc) (graph A neg) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have good : Admissible (graph C hc) := RelayChain.Obstructions.admissible_of_embedding sub adm
  apply ordered hc good _ q hq (Singleton.intrinsic_eq C q) size
  intro i j ne nz
  apply support i j ne
  rcases lt_or_gt_of_ne nz with lt | gt
  · exact ((signs i j).1.mp lt).ne
  · exact ((signs i j).2.mp gt).ne'

omit hn ha in
theorem reducible_of_five (five : Block.FiveExclusion) : Coverage.ReducibleSuffices :=
  Block.reducible_of_blocks four_ordered five

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``no_star, ``ordered, ``four_ordered, ``reducible_of_five] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Four
