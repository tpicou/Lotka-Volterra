import Maths.LotkaVolterraRelayReduction.CertifiedFace
import Maths.LotkaVolterraRelayReduction.CycleAttraction

/-! A finite sum-of-squares certificate on the surviving resident block
identifies the actual omega limit on a connection face. -/
namespace Maths.LotkaVolterraRelayReduction.CertifiedFace
open Set Filter Topology Function
open Maths.Counterexample Maths.SixSpeciesClassification.ResidentMeanBridge RelayChain.BoxFlow
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Sink (D : Input ι) where
  node : ι → ℚ
  diag : ι → ℚ
  gap : ℚ
  L : ι → ι → ℚ
  piv : ι → ℚ

namespace Sink
variable {D : Input ι} (S : Sink D)

/-- The losing row and column are set to zero in this quadratic form. -/
def entry (i j : ι) : ℚ := if j = D.loser then 0 else S.diag i * D.A i j
def margin (i : ι) : ℚ := if i = D.loser then 0 else S.gap

def Valid : Prop :=
  S.node D.loser = 0 ∧ S.diag D.loser = 0 ∧ 0 < S.gap ∧
  (∀ i, 0 ≤ S.piv i) ∧
  (∀ i, i ≠ D.loser → 0 < S.node i ∧ 0 < S.diag i ∧ D.r i + ∑ j, D.A i j*S.node j = 0) ∧
  (∀ i j, -(S.entry i j + S.entry j i) =
    (if i = j then 2*S.margin i else 0) + ∑ k, S.piv k * S.L k i * S.L k j)
instance : Decidable S.Valid := by unfold Valid; infer_instance

omit [DecidableEq ι] in
private theorem quadratic_expand (g : ι → ι → ℝ) (v : ι → ℝ) :
    (∑ i, ∑ j, (g i j + g j i)*v i*v j) = 2*∑ i, ∑ j, g i j*v i*v j := by
  simp only [add_mul,Finset.sum_add_distrib]
  have swap : (∑ i, ∑ j, g j i*v i*v j) = ∑ i, ∑ j, g i j*v i*v j := by
    rw [Finset.sum_comm]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [swap]; ring

omit [DecidableEq ι] in
private theorem gram_nonneg (P : ι → ℝ) (L : ι → ι → ℝ) (v : ι → ℝ)
    (hp : ∀ k, 0 ≤ P k) : 0 ≤ ∑ i, ∑ j, (∑ k, P k*L k i*L k j)*v i*v j := by
  calc
    0 ≤ ∑ k, P k*(∑ i, L k i*v i)^2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg _)
    _ = _ := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem coercive (h : S.Valid) (v : ι → ℝ) (hl : v D.loser = 0) :
    (∑ i, ∑ j, (S.entry i j : ℝ)*v i*v j) ≤ -(S.gap : ℝ)*∑ i, (v i)^2 := by
  have eq (i j : ι) :
      -((S.entry i j : ℝ) + (S.entry j i : ℝ)) =
      (if i = j then 2*(S.margin i : ℝ) else 0) +
      ∑ k, (S.piv k : ℝ)*(S.L k i : ℝ)*(S.L k j : ℝ) := by
    split_ifs <;> rename_i hij <;> simpa [hij] using congrArg (fun a : ℚ => (a : ℝ)) (h.2.2.2.2.2 i j)
  have decomp :
      -(∑ i, ∑ j, ((S.entry i j : ℝ) + (S.entry j i : ℝ))*v i*v j) =
      2*(S.gap : ℝ)*(∑ i, (v i)^2) +
      ∑ i, ∑ j, (∑ k, (S.piv k : ℝ)*(S.L k i : ℝ)*(S.L k j : ℝ))*v i*v j := by
    simp_rw [← Finset.sum_neg_distrib,← neg_mul,eq,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases hi : i = D.loser
    · subst i; simp [hl]
    · simp [margin,hi]; ring
  rw [quadratic_expand] at decomp
  linarith only [decomp,gram_nonneg (fun i => (S.piv i : ℝ)) (fun i j => (S.L i j : ℝ)) v
    (fun i => by exact_mod_cast h.2.2.2.1 i)]

def point (i : ι) : ℝ := S.node i
noncomputable def energy (x : ι → ℝ) : ℝ :=
  ∑ i, (S.diag i : ℝ) * coordinateEntropy (S.point i) (x i)

theorem drift (h : S.Valid) (x : ι → ℝ) (hl : x D.loser = 0) :
    ∑ i, (S.diag i : ℝ)*(x i-S.point i)*D.rate x i ≤
      -(S.gap : ℝ)*∑ i, (x i-S.point i)^2 := by
  let v := fun i => x i-S.point i
  have vl : v D.loser = 0 := by simp [v,point,hl,h.1]
  apply le_trans _ (S.coercive h v vl)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = D.loser
  · subst i; simp [h.2.1,entry]
  have rest : (D.r i : ℝ) + ∑ j, (D.A i j : ℝ)*S.point j = 0 := by
    unfold point
    exact_mod_cast (h.2.2.2.2.1 i hi).2.2
  have rate : D.rate x i = ∑ j, (D.A i j : ℝ)*v j := by
    simp only [Input.rate,affineGrowth,v,mul_sub,Finset.sum_sub_distrib]
    linarith only [rest]
  rw [rate,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = D.loser
  · subst j; simp [vl]
  · simp [entry,hj,v]; ring

/-- A compact invariant part of the resident interior consists of its
equilibrium, by maximizing the strict Volterra entropy along complete orbits. -/
theorem rigid_limit (h : S.Valid) (M : Model D.field D.upper)
    (x : ℝ → Box D.upper) (l : Filter ℝ)
    (shift : ∀ a : ℝ, Tendsto (fun t : ℝ => t+a) l l)
    (law : ∀ s ≥ 0, ∀ᶠ t : ℝ in l, x (t+s) = M.flow s (x t))
    (y : Box D.upper) (hy : MapClusterPt y l x)
    (coords : ∀ v, MapClusterPt v l x →
      v.val D.loser = 0 ∧ ∀ i ≠ D.loser, 0 < v.val i) :
    y.val = S.point := by
  let K := {v : Box D.upper | MapClusterPt v l x}
  have compact : IsCompact K := isClosed_setOfPred_clusterPt.isCompact
  let E := fun v : Box D.upper => S.energy v.val
  have cont : ContinuousOn E K := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun u : Box D.upper => ∑ i, (S.diag i : ℝ)*coordinateEntropy (S.point i) (u.val i)) v
    apply tendsto_finsetSum
    intro i _
    by_cases hi : i = D.loser
    · subst i; simp [h.2.1]
    · unfold coordinateEntropy
      have c : ContinuousAt (fun u : Box D.upper => u.val i) v :=
        ((continuous_apply i).comp continuous_subtype_val).continuousAt
      exact continuousAt_const.mul ((c.sub continuousAt_const).sub
        (continuousAt_const.mul ((c.log ((coords v hv).2 i hi).ne').sub continuousAt_const)))
  have nonneg (v : Box D.upper) (hv : v ∈ K) : 0 ≤ E v := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i = D.loser
    · subst i; simp [h.2.1]
    · exact mul_nonneg (by exact_mod_cast (h.2.2.2.2.1 i hi).2.1.le)
        (coordinateEntropy_nonneg (by dsimp [point]; exact_mod_cast (h.2.2.2.2.1 i hi).1) ((coords _ hv).2 i hi))
  have atMax (v : Box D.upper) (hv : v ∈ K) (hm : IsMaxOn E K v) : v.val = S.point := by
    obtain ⟨path,h0,inside,evol⟩ := CycleAttraction.complete_in_limit M.flow
      (fun s _ => M.continuous.comp (continuous_const.prodMk continuous_id))
      x l shift law hv
    let back := path (-1)
    have reach : M.flow 1 back = v := by simpa [back,h0] using (evol (-1) 1 zero_le_one).symm
    have near : ∀ᶠ t in 𝓝 (1:ℝ), M.flow t back ∈ K := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      rw [← evol (-1) t ht.le]
      exact inside _
    have top : IsLocalMax (fun t => E (M.flow t back)) 1 :=
      near.mono (fun t ht => by change E (M.flow t back) ≤ E (M.flow 1 back); rw [reach]; exact isMaxOn_iff.mp hm _ ht)
    have d (i : ι) : HasDerivAt
        (fun t => (S.diag i : ℝ)*coordinateEntropy (S.point i) ((M.flow t back).val i))
        ((S.diag i : ℝ)*(v.val i-S.point i)*D.rate v.val i) 1 := by
      by_cases hi : i = D.loser
      · subst i; simpa [h.2.1] using (hasDerivAt_const (1:ℝ) (0:ℝ))
      · have deriv := hasDerivAt_pi.mp (M.deriv back 1 zero_lt_one) i
        have pos : 0 < (M.flow 1 back).val i := reach ▸ (coords v hv).2 i hi
        have ent := (coordinateEntropy_derivative (a := S.point i) deriv pos).const_mul (S.diag i : ℝ)
        simpa only [reach,mul_assoc] using ent
    have hz := top.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i))
    have drift := S.drift h v.val (coords _ hv).1
    rw [hz] at drift
    have hg : 0 < (S.gap : ℝ) := by exact_mod_cast h.2.2.1
    have sq : (∑ i, (v.val i - S.point i)^2) ≤ 0 := by
      by_contra! pos
      linarith only [mul_pos hg pos,drift]
    funext i
    have b := (Finset.single_le_sum (s := Finset.univ) (f := fun j => (v.val j-S.point j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans sq
    nlinarith [sq_nonneg (v.val i-S.point i)]
  obtain ⟨v,hv,hm⟩ := compact.exists_isMaxOn ⟨y,hy⟩ cont
  have ez : E v = 0 := by
    change S.energy v.val = 0
    rw [atMax v hv hm]
    simp [energy,coordinateEntropy]
  apply atMax y hy
  intro u hu
  exact ((isMaxOn_iff.mp hm _ hu).trans_eq ez).trans (nonneg _ hy)

/-- Every positive point of the certified connecting face converges to
the specified saddle for the actual polynomial LV differential equations. -/
theorem converges_of_conditions (ok : D.Conditions) (h : S.Valid) (M : Model D.field D.upper)
    (z : Box D.upper) (pos : ∀ i, 0 < z.val i) :
    Tendsto (fun t => (M.flow t z).val) atTop (𝓝 S.point) := by
  obtain ⟨C,δ,hδ,loss⟩ := D.exponential_loss_of_conditions ok M z pos
  have vanish : Tendsto (fun t => (M.flow t z).val D.loser) atTop (𝓝 0) := by
    have lim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using lim.const_mul C) (.of_forall fun t => (M.flow t z).property.1 _) loss
  obtain ⟨d,hd,keep⟩ := D.target_persists_of_conditions ok M
  have coords (y : Box D.upper) (hy : MapClusterPt y atTop (fun t => M.flow t z)) :
      y.val D.loser = 0 ∧ ∀ i ≠ D.loser, 0 < y.val i := by
    have co (i : ι) : Continuous (fun y : Box D.upper => y.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    constructor
    · obtain ⟨u,hu,lim⟩ := mapClusterPt_iff_ultrafilter.mp hy
      exact tendsto_nhds_unique ((co _).continuousAt.tendsto.comp lim) (vanish.mono_left hu)
    · intro i hi
      have bound := (isClosed_le continuous_const (co i)).mem_of_mapClusterPt hy
        ((keep z (fun j _ => pos j)).mono fun t ht => ht i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩))
      exact hd.trans_le bound
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun t => (M.flow t z).property)
  intro y hy cl
  let v : Box D.upper := ⟨y,hy⟩
  have hc : MapClusterPt v atTop (fun t => M.flow t z) := by
    obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp cl
    exact mapClusterPt_iff_ultrafilter.mpr ⟨U,hU,tendsto_subtype_rng.mpr hu⟩
  exact S.rigid_limit h M _ atTop (fun a => tendsto_id.atTop_add tendsto_const_nhds)
    (fun s hs => (eventually_ge_atTop (0:ℝ)).mono fun t ht => (M.add s hs t ht z).symm) v hc coords

theorem converges (ok : D.Valid) (h : S.Valid) (M : Model D.field D.upper)
    (z : Box D.upper) (pos : ∀ i, 0 < z.val i) :
    Tendsto (fun t => (M.flow t z).val) atTop (𝓝 S.point) :=
  S.converges_of_conditions (D.conditions ok) h M z pos

end Sink
end Maths.LotkaVolterraRelayReduction.CertifiedFace
