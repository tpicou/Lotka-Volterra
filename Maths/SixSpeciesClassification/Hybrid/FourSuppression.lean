import Maths.SixSpeciesClassification.Hybrid.FourSigns
import Maths.SixSpeciesClassification.Hybrid.FourCycles
import Maths.SixSpeciesClassification.Hybrid.BlockFaces

/-! A direct or two-step explanation of each failed invasion at an
eligible species. This comparison uses the formal face at P, which is
allowed to have arbitrary resident signs. -/
namespace Maths.SixSpeciesClassification.Hybrid.Four
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_resident_of_principal)
open Block (Supported)
noncomputable section

theorem four_set {D : Face} (size : D.card ≤ 4) {i j k l : Species}
    (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∀ u ∈ D, u = i ∨ u = j ∨ u = k ∨ u = l := by
  have sub : ({i,j,k,l} : Face) ⊆ D := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
    · exact hl
  have count : ({i,j,k,l} : Face).card = 4 := by simp [ij,ik,il,jk,jl,kl]
  have eq := Finset.eq_of_subset_of_card_le sub (size.trans_eq count.symm)
  intro u hu
  rw [← eq] at hu
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hu

/-- j suppresses i directly or through one ineligible active species.
In the latter case both j and the intermediate are actual residents. -/
def Suppresses (B : Interaction) (r : State) (D G : Face) (i j : Species) : Prop :=
  B i j < 0 ∨ ∃ k ∈ D, k ∉ G ∧ Cross (B i k) (B k j) ∧ PairBlock B r D i j k

variable {B : Interaction} (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))

include hn in
/-- A missing independent logistic population has positive growth on
every support on which it is absent. -/
theorem padded_in_prefix (r q : State) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, perCapita B r q i = 0) {D P : Face}
    (supported : Supported B D) (blocked : Blocked (feasible B r) (rate B r) P) :
    ∀ i, i ∉ D → i ∈ P := by
  intro i outside
  by_contra missing
  obtain ⟨S,_,absent,_,nonpos⟩ := blocked i missing
  have h := diff_rates B r (formalFace B r S) q i
  rw [eq i,sub_zero,Finset.sum_eq_single i] at h
  · rw [formalFace_absent B r S i absent,zero_sub] at h
    exact nonpos.not_gt ((mul_pos_of_neg_of_neg (hn i) (neg_neg_of_pos (hq i))).trans_eq h)
  · intro j _ ne
    have zero : B i j = 0 := by
      by_contra nz
      exact outside (supported i j (Ne.symm ne) nz).1
    rw [zero,zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

include hn ha

/-- The unique other active resident forces the deviation of k to
have the sign of the input from j. This step uses that k either belongs
to P or has nonpositive growth there. -/
private theorem deviation (r : State) {P S : Face} (_sub : P ⊆ S)
    (fs : feasible B r S) {j k : Species} (js : j ∈ S) (jp : j ∉ P) (ks : k ∈ S)
    (kg : k ∉ eligible B r P) (jk : j ≠ k)
    (others : ∀ l, l ≠ k → l ≠ j → B k l * (formalFace B r S l - formalFace B r P l) = 0) :
    let d := formalFace B r S k - formalFace B r P k
    (0 < d → 0 < B k j) ∧ (d < 0 → B k j < 0) := by
  let x := formalFace B r S
  let y := formalFace B r P
  let f (l : Species) := B k l * (x l - y l)
  have eq : f k + f j = -perCapita B r y k := by
    have total : (∑ l, f l) = -perCapita B r y k := by
      rw [show (∑ l, f l) = perCapita B r x k - perCapita B r y k from diff_rates B r x y k]
      have res : perCapita B r x k = 0 :=
        formalFace_resident_of_principal B r (principal_of_admissible hn ha) S k ks
      rw [res,zero_sub]
    rw [← total,← Finset.sum_erase_add _ f (Finset.mem_univ k),add_comm]
    congr 1
    symm
    apply Finset.sum_eq_single j
    · intro l hl ne
      exact others l (Finset.mem_erase.mp hl).1 ne
    · exact fun h => (h (Finset.mem_erase.mpr ⟨jk,Finset.mem_univ j⟩)).elim
  have dj : 0 < x j - y j := by
    dsimp [x,y]
    rw [formalFace_absent B r P j jp,sub_zero]
    exact fs j js
  have base (hit : k ∈ P) : perCapita B r y k = 0 :=
    formalFace_resident_of_principal B r (principal_of_admissible hn ha) P k hit
  constructor
  · intro pos
    have low : perCapita B r y k ≤ 0 := by
      by_cases hit : k ∈ P
      · exact (base hit).le
      · exact le_of_not_gt fun h => kg ((mem_eligible B r P k).mpr ⟨hit,h⟩)
    have fk : f k < 0 := mul_neg_of_neg_of_pos (hn k) pos
    have fj : 0 < f j := by linarith only [eq,fk,low]
    exact lt_of_not_ge fun h => fj.not_ge (mul_nonpos_of_nonpos_of_nonneg h dj.le)
  · intro neg
    have hit : k ∈ P := by
      by_contra absent
      rw [formalFace_absent B r P k absent,sub_zero] at neg
      exact neg.not_gt (fs k ks)
    have fk : 0 < f k := mul_pos_of_neg_of_neg (hn k) neg
    have fj : f j < 0 := by linarith only [eq,fk,base hit]
    exact lt_of_not_ge fun h => fj.not_ge (mul_nonneg h dj.le)

/-- A blocker omits at least two active species. When one of the
remaining residents k is ineligible, there can be just one other
active resident j, and j must be eligible. -/
theorem suppressor (r : State) {D P : Face} (size : D.card ≤ 4) (supported : Supported B D)
    (full : feasible B r Finset.univ)
    (padded : ∀ l, l ∉ D → l ∈ P) (blocked : Blocked (feasible B r) (rate B r) P)
    (i : Species) (hi : i ∈ eligible B r P) :
    ∃ j ∈ eligible B r P, i ≠ j ∧ Suppresses B r D (eligible B r P) i j := by
  obtain ⟨ip,pos⟩ := (mem_eligible B r P i).mp hi
  obtain ⟨S,inc,miss,fs,nonpos⟩ := blocked i ip
  let x := formalFace B r S
  let y := formalFace B r P
  have neg : (∑ l, B i l * (x l - y l)) < 0 := by
    rw [diff_rates B r x y]
    exact sub_neg.mpr (nonpos.trans_lt pos)
  have pick : ∃ k, B i k * (x k - y k) < 0 := by
    by_contra! none
    exact neg.not_ge (Finset.sum_nonneg fun l _ => none l)
  obtain ⟨k,hk⟩ := pick
  have ks : k ∈ S := by
    by_contra absent
    simp [x,y,absent,show k ∉ P from fun h => absent (inc h)] at hk
  have ik : i ≠ k := fun h => miss (h.symm ▸ ks)
  have nz : B i k ≠ 0 := by intro h; rw [h,zero_mul] at hk; exact lt_irrefl _ hk
  obtain ⟨id, kd⟩ := supported i k ik nz
  by_cases kg : k ∈ eligible B r P
  · have kp := ((mem_eligible B r P k).mp kg).1
    have diff : 0 < x k - y k := by
      dsimp [x,y]
      rw [formalFace_absent B r P k kp,sub_zero]
      exact fs k ks
    exact ⟨k,kg,ik,Or.inl (lt_of_not_ge fun h => hk.not_ge (mul_nonneg h diff.le))⟩
  have lt : P ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inc,?_⟩
    intro same
    subst S
    exact nonpos.not_gt pos
  obtain ⟨j,js,jg⟩ := eligible_in hn ha r P S lt fs
  have jp := ((mem_eligible B r P j).mp jg).1
  have jd : j ∈ D := by by_contra h; exact jp (padded j h)
  have jk : j ≠ k := fun h => kg (h ▸ jg)
  have ij : i ≠ j := fun h => miss (h.symm ▸ js)
  have proper : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S,fun h => miss (h.symm ▸ Finset.mem_univ i)⟩
  obtain ⟨l,_,lg⟩ := eligible_in hn ha r S Finset.univ proper full
  obtain ⟨ls,lp⟩ := (mem_eligible B r S l).mp lg
  have ld : l ∈ D := by by_contra h; exact ls (inc (padded l h))
  have il : i ≠ l := by rintro rfl; exact nonpos.not_gt lp
  have jl : j ≠ l := fun h => ls (h ▸ js)
  have kl : k ≠ l := fun h => ls (h ▸ ks)
  have casesD := four_set size id jd kd ld ij ik il jk jl kl
  have shape (u) : u ∈ S ↔ u ∉ D ∨ u = j ∨ u = k := by
    constructor
    · intro us
      by_cases ud : u ∈ D
      · rcases casesD u ud with rfl | rfl | rfl | rfl
        · exact (miss us).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (ls us).elim
      · exact Or.inl ud
    · rintro (out | rfl | rfl)
      · exact inc (padded u out)
      · exact js
      · exact ks
  have others (u) (uk : u ≠ k) (uj : u ≠ j) : B k u * (x u - y u) = 0 := by
    by_cases nz : B k u ≠ 0
    · have ud := (supported k u (Ne.symm uk) nz).2
      have absent : u ∉ S := by simp [shape,ud,uj,uk]
      simp [x,y,absent,show u ∉ P from fun h => absent (inc h)]
    · rw [not_not.mp nz,zero_mul]
  have dev := deviation hn ha r inc fs js jp ks kg jk others
  refine ⟨j,jg,ij,Or.inr ⟨k,kd,kg,?_,S,shape,fs,nonpos⟩⟩
  rcases mul_neg_iff.mp hk with posneg | negpos
  · exact Or.inr ⟨posneg.1,dev.2 posneg.2⟩
  · exact Or.inl ⟨negpos.1,dev.1 negpos.2⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``four_set, ``padded_in_prefix, ``suppressor] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Four
