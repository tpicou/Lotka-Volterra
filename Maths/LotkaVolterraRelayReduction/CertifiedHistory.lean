import Maths.LotkaVolterraRelayReduction.CertifiedUniqueness

/-! Isolating the certified connection on its coordinate facet. -/
namespace Maths.LotkaVolterraRelayReduction.CertifiedFace
open Set Filter Topology Function RelayChain.BoxFlow
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Input ι}

/-- At most one of the invader and loser is missing, and every common resident is present. -/
def Guard (B : Branch D) (v : ι → ℝ) : Prop :=
  (∀ i ≠ B.invader, 0 < v i) ∨ (∀ i ≠ D.loser, 0 < v i)

omit [DecidableEq ι] in
theorem guard_open (B : Branch D) : IsOpen {v | Guard B v} := by
  have op (a : ι) : IsOpen {v : ι → ℝ | ∀ i ≠ a, 0 < v i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply i)
  exact (op B.invader).union (op D.loser)

omit [DecidableEq ι] in
theorem throughout (M : Model D.field D.upper) (x : ℝ → Box D.upper) (law : Evolution M x)
    (t : ℝ) (i : ι) : 0 < (x t).val i ↔ 0 < (x 0).val i := by
  rcases le_total 0 t with ht | ht
  · simpa [← law 0 t ht] using support_flow M (x 0) i ht
  · simpa [← law t (-t) (neg_nonneg.mpr ht)] using (support_flow M (x t) i (neg_nonneg.mpr ht)).symm

private theorem past_node (S : Sink D) (hs : S.Valid) (M : Model D.field D.upper)
    (x : ℝ → Box D.upper) (law : Evolution M x)
    (coords : ∀ y, MapClusterPt y atBot x → y.val D.loser = 0 ∧ ∀ i ≠ D.loser, 0 < y.val i) :
    Tendsto (fun t => (x t).val) atBot (𝓝 S.point) := by
  let u := Ultrafilter.of (atBot : Filter ℝ)
  let p := (u.map x).lim
  have hp : MapClusterPt p atBot x := mapClusterPt_iff_ultrafilter.mpr
    ⟨u,Ultrafilter.of_le _,(u.map x).le_nhds_lim⟩
  have rigid (y : Box D.upper) (hy : MapClusterPt y atBot x) :=
    S.rigid_limit hs M x atBot (fun _ => tendsto_id.atBot_add tendsto_const_nhds)
      (fun s ht => .of_forall fun t => law t s ht) y hy coords
  have lim : Tendsto x atBot (𝓝 p) := isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (.of_forall fun _ => mem_univ _) (fun y _ hy => Subtype.ext ((rigid y hy).trans (rigid p hp).symm))
  rw [← rigid p hp]
  exact continuous_subtype_val.continuousAt.tendsto.comp lim

/-- A positive complete orbit cannot accumulate backwards at a point with all
target residents present. The signed log combination grows without bound backwards. -/
private theorem past_missing (ok : D.Conditions) (M : Model D.field D.upper)
    (x : ℝ → Box D.upper) (law : Evolution M x) (pos : ∀ t i, 0 < (x t).val i)
    (y : Box D.upper) (hy : MapClusterPt y atBot x) : ¬ (∀ i ≠ D.loser, 0 < y.val i) := by
  intro surviving
  let w := fun i => (D.loss i : ℝ)
  let L := fun t => ∑ i, w i * Real.log ((x t).val i)
  let b : ℝ := D.intercept D.loss
  have hb : b < 0 := by dsimp [b]; exact_mod_cast ok.loss_neg
  have wl : w D.loser = 1 := by dsimp [w]; exact_mod_cast ok.loss_one
  have dL (t : ℝ) : HasDerivAt L (∑ i, w i * D.rate (x t).val i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    convert (hasDerivAt_pi.mp (evolution_deriv M law t) i).log (pos t i).ne' using 1
    change _ = (x t).val i * _ / (x t).val i
    field_simp [(pos t i).ne']
  have mono : Antitone (fun t => L t-b*t) := by
    apply antitone_of_hasDerivAt_nonpos (f':=fun t => (∑ i, w i * D.rate (x t).val i)-b*1)
      (fun t => (dL t).sub ((hasDerivAt_id t).const_mul b))
    intro t
    have bound := D.weighted D.loss (x t).val
    have neg : (∑ j, (D.slope D.loss j : ℝ)*(x t).val j) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast ok.loss_slopes j) ((x t).property.1 j))
    dsimp [w,b]; linarith
  have grow : Tendsto L atBot atTop := by
    rw [tendsto_atTop]
    intro c
    filter_upwards [eventually_le_atBot (min (0:ℝ) ((c-L 0)/b))] with t ht
    have h := mono (ht.trans (min_le_left ..))
    have enough := (le_div_iff_of_neg hb).mp (ht.trans (min_le_right ..))
    dsimp only at h; linarith
  obtain ⟨u,sub,lim⟩ := mapClusterPt_iff_ultrafilter.mp hy
  let R := fun v : Box D.upper => ∑ i ∈ D.target, w i * Real.log (v.val i)
  have rc : ContinuousAt R y := by
    apply tendsto_finsetSum
    intro i hi
    exact continuousAt_const.mul (((continuous_apply i).comp continuous_subtype_val).continuousAt.log
      (surviving i (Finset.mem_erase.mp hi).1).ne')
  have small := (rc.tendsto.comp lim).eventually (eventually_lt_nhds (show R y < R y + 1 by linarith))
  have big := ((grow.mono_left sub).eventually_ge_atTop (Real.log (D.upper D.loser)+R y+2))
  obtain ⟨t,hs,hl⟩ := (small.and big).exists
  have split : L t = Real.log ((x t).val D.loser) + R (x t) := by
    rw [show Real.log ((x t).val D.loser) = w D.loser * Real.log ((x t).val D.loser) by rw [wl,one_mul]]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have bound := Real.log_le_log (pos t D.loser) ((x t).property.2 D.loser)
  change R (x t) < R y + 1 at hs
  linarith

/-- Every complete orbit whose past stays in the guarded part of a facet is
on its certified edge or one of its two endpoints. Only the cluster points
and the current state need to satisfy the guard. -/
theorem classify_of_conditions (B : Branch D) (bok : B.Valid) (S : Sink D) (hs : S.Valid)
    (ok : D.Conditions) (M : Model D.field D.upper)
    (e : ℝ → Box D.upper) (elaw : Evolution M e) (epos : ∀ t i, 0 < (e t).val i)
    (epast : Tendsto e atBot (𝓝 (B.base bok)))
    (x : ℝ → Box D.upper) (law : Evolution M x)
    (now : Guard B (x 0).val) (past : ∀ y, MapClusterPt y atBot x → Guard B y.val) :
    (x 0).val = B.source.point ∨ (x 0).val = S.point ∨ x 0 ∈ range e := by
  have off (i : ι) (missing : (x 0).val i = 0) (t : ℝ) : (x t).val i = 0 := by
    apply le_antisymm _ ((x t).property.1 i)
    exact le_of_not_gt (fun hp => ((throughout M x law t i).mp hp).ne' missing)
  have clusterOff (i : ι) (missing : (x 0).val i = 0) (y : Box D.upper) (hy : MapClusterPt y atBot x) :
      y.val i = 0 := (isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const).mem_of_mapClusterPt
        hy (.of_forall (off i missing))
  by_cases az : (x 0).val B.invader = 0
  · have res (v : ι → ℝ) (g : Guard B v) (zero : v B.invader = 0) : ∀ i ≠ B.invader, 0 < v i := by
      rcases g with h | h
      · exact h
      · exact False.elim ((ne_of_gt (h _ bok.2.1)) zero)
    have cp (y : Box D.upper) (hy : MapClusterPt y atBot x) :=
      And.intro (clusterOff _ az y hy) (res _ (past y hy) (clusterOff _ az y hy))
    exact Or.inl (B.source.resident_endpoint bok.1 M x law (past_node B.source bok.1 M x law cp)
      (fun t _ i hi => (throughout M x law t i).mpr (res _ now az i hi)) az)
  by_cases lz : (x 0).val D.loser = 0
  · have res (v : ι → ℝ) (g : Guard B v) (zero : v D.loser = 0) : ∀ i ≠ D.loser, 0 < v i := by
      rcases g with h | h
      · exact False.elim ((ne_of_gt (h _ bok.2.1.symm)) zero)
      · exact h
    have cp (y : Box D.upper) (hy : MapClusterPt y atBot x) :=
      And.intro (clusterOff _ lz y hy) (res _ (past y hy) (clusterOff _ lz y hy))
    exact Or.inr (Or.inl (S.resident_endpoint hs M x law (past_node S hs M x law cp)
      (fun t _ i hi => (throughout M x law t i).mpr (res _ now lz i hi)) lz))
  have pos (t : ℝ) (i : ι) : 0 < (x t).val i := by
    apply (throughout M x law t i).mpr
    rcases now with h | h
    · by_cases eq : i = B.invader
      · subst i; exact lt_of_le_of_ne ((x 0).property.1 _) (Ne.symm az)
      · exact h i eq
    · by_cases eq : i = D.loser
      · subst i; exact lt_of_le_of_ne ((x 0).property.1 _) (Ne.symm lz)
      · exact h i eq
  have cp (y : Box D.upper) (hy : MapClusterPt y atBot x) :
      y.val B.invader = 0 ∧ ∀ i ≠ B.invader, 0 < y.val i := by
    have missed := past_missing ok M x law pos y hy
    have residents := (past y hy).resolve_right missed
    refine ⟨le_antisymm (le_of_not_gt ?_) (y.property.1 _),residents⟩
    intro hp
    apply missed
    intro i _
    by_cases hi : i = B.invader
    · simpa [hi] using hp
    · exact residents _ hi
  have lim := past_node B.source bok.1 M x law cp
  have meet := B.outgoing_orbits_meet bok (fun t => (x t).val) (fun t => (e t).val)
    (fun t => hasDerivAt_pi.mp (evolution_deriv M law t))
    (fun t => hasDerivAt_pi.mp (evolution_deriv M elaw t)) lim
    (continuous_subtype_val.continuousAt.tendsto.comp epast)
    (fun t => pos t _) (fun t => epos t _)
  have ax (i : ι) (hz : B.source.point i = 0) (hi : i ≠ B.invader) : False :=
    (by change 0 < (B.source.node i : ℝ); exact_mod_cast (bok.1.2.2.2.2.1 i hi).1 : 0 < B.source.point i).ne' hz
  obtain ⟨s,eq⟩ := meet (fun _ i hz hi => (ax i hz hi).elim) (fun _ i hz hi => (ax i hz hi).elim) 0
  exact Or.inr (Or.inr ⟨s,Subtype.ext eq.symm⟩)

theorem classify (B : Branch D) (bok : B.Valid) (S : Sink D) (hs : S.Valid)
    (ok : D.Valid) (M : Model D.field D.upper)
    (e : ℝ → Box D.upper) (elaw : Evolution M e) (epos : ∀ t i, 0 < (e t).val i)
    (epast : Tendsto e atBot (𝓝 (B.base bok)))
    (x : ℝ → Box D.upper) (law : Evolution M x)
    (now : Guard B (x 0).val) (past : ∀ y, MapClusterPt y atBot x → Guard B y.val) :
    (x 0).val = B.source.point ∨ (x 0).val = S.point ∨ x 0 ∈ range e :=
  classify_of_conditions B bok S hs (D.conditions ok) M e elaw epos epast x law now past

end
end Maths.LotkaVolterraRelayReduction.CertifiedFace
