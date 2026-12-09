import Maths.LotkaVolterraRelayReduction.CertifiedSink
import Maths.Counterexample.CompactEdges

namespace Maths.LotkaVolterraRelayReduction.CertifiedFace
open Set Filter Topology Function Metric Maths.Counterexample RelayChain.BoxFlow
noncomputable section

/-- Taking first exits of points tending to a fixed point constructs an
entire orbit with its whole negative history in the closed exit ball. -/
theorem exit_history {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : ℝ → X → X) (cF : Continuous (uncurry F)) (zero : ∀ x, F 0 x = x)
    (add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (p : X) (fixed : ∀ t ≥ 0, F t p = p) {r : ℝ} (rp : 0 < r)
    (escape : ∀ V ∈ 𝓝 p, ∃ z ∈ V, ∃ b ≥ (0:ℝ), r < dist (F b z) p) :
    ∃ x : ℝ → X, (∀ t, ∀ s ≥ 0, x (t+s) = F s (x t)) ∧
      (∀ t ≤ 0, dist (x t) p ≤ r) ∧ dist (x 0) p = r := by
  have exits (n : ℕ) : ∃ z : X, ∃ T : ℝ, (n:ℝ) < T ∧ dist (F T z) p = r ∧
      ∀ s ∈ Icc (0:ℝ) T, dist (F s z) p ≤ r := by
    obtain ⟨U,V,opU,opV,u,vp,prod⟩ := generalized_tube_lemma
      (isCompact_Icc (a:= (0:ℝ)) (b:= (n:ℝ))) (isCompact_singleton (x := p))
      ((isOpen_ball (x:=p) (ε:=r)).preimage cF)
      (fun ⟨t,x⟩ hx => by
        have eq : x = p := hx.2
        subst x
        change dist (F t p) p < r
        rw [fixed t hx.1.1,dist_self]; exact rp)
    obtain ⟨z,hz,b,hb,far⟩ := escape V (opV.mem_nhds (vp (mem_singleton p)))
    have near (s : ℝ) (hs : s ∈ Icc (0:ℝ) (n:ℝ)) : dist (F s z) p < r :=
      @prod (s,z) ⟨u hs,hz⟩
    have c : Continuous (fun t => dist (F t z) p) :=
      (cF.comp (continuous_id.prodMk continuous_const)).dist continuous_const
    obtain ⟨t,ht,eq,inside⟩ := first_exit c hb (near 0 ⟨le_rfl,Nat.cast_nonneg _⟩).le far.le
    exact ⟨z,t,lt_of_not_ge (fun le => (near t ⟨ht.1,le⟩).ne eq),eq,inside⟩
  choose z T late eq inside using exits
  have top : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => (late n).le) tendsto_natCast_atTop_atTop
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have sub : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let w := fun t n => F (T n+t) (z n)
  let x := fun t => (u.map (w t)).lim
  have lim (t : ℝ) : Tendsto (w t) (u : Filter ℕ) (𝓝 (x t)) := (u.map (w t)).le_nhds_lim
  have times (t : ℝ) : ∀ᶠ n in (u : Filter ℕ), 0 ≤ T n + t := by
    filter_upwards [(top.eventually_ge_atTop (-t)).filter_mono sub] with n h
    linarith
  refine ⟨x,?_,?_,?_⟩
  · intro t s hs
    apply tendsto_nhds_unique (lim (t+s))
    apply (((cF.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto).comp (lim t)).congr'
    filter_upwards [times t] with n h
    simpa [w,add_assoc] using add s hs _ h (z n)
  · intro t ht
    apply le_of_tendsto ((lim t).dist (tendsto_const_nhds (x:=p)))
    filter_upwards [times t] with n h using inside n _ ⟨h,by linarith⟩
  · exact tendsto_nhds_unique ((lim 0).dist (tendsto_const_nhds (x:=p)))
      (tendsto_const_nhds.congr (fun n => by simp [w,eq]))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Input ι}

abbrev Evolution (M : Model D.field D.upper) (x : ℝ → Box D.upper) :=
  ∀ t, ∀ s ≥ 0, x (t+s) = M.flow s (x t)

theorem evolution_deriv (M : Model D.field D.upper) {x : ℝ → Box D.upper}
    (law : Evolution M x) (t : ℝ) : HasDerivAt (fun s => (x s).val) (D.field (x t).val) t := by
  let back := x (t-1)
  have eqn (u : ℝ) (hu : t-1 < u) : (x u).val = (M.flow (u-(t-1)) back).val := by
    dsimp [back]
    rw [← law _ _ (by linarith)]; congr 2; ring
  have hd := (M.deriv back (t-(t-1)) (by linarith)).scomp t ((hasDerivAt_id t).sub_const (t-1))
  rw [eqn t (by linarith)]
  apply (by simpa only [one_smul,Function.comp_def,id_eq] using hd :
    HasDerivAt (fun u => (M.flow (u-(t-1)) back).val) _ t).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show t-1<t by linarith)] with u hu using eqn u hu

theorem support_flow (M : Model D.field D.upper) (z : Box D.upper)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 < (M.flow t z).val i ↔ 0 < z.val i := by
  refine ⟨?_,fun h => D.coordinate_pos M z i h ht⟩
  let path := fun t => (M.flow t z).val
  have cont : Continuous path := continuous_subtype_val.comp
    (M.continuous.comp (continuous_id.prodMk (continuous_const (y := z))))
  have growthCont : Continuous (fun t => D.rate (path t) i) := by
    unfold Input.rate Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth
    fun_prop
  have he := Maths.SixSpeciesClassification.TerminalTrap.coordinate_evolution
    (fun t => path t i) (fun t => D.rate (path t) i)
    ((continuous_apply i).comp cont) growthCont ht
    (fun t h => hasDerivAt_pi.mp (M.deriv z t h.1) i)
  intro hp
  change 0 < path t i at hp
  rw [he] at hp
  simpa [path,M.zero] using (pos_of_mul_pos_left hp (Real.exp_pos _).le)

def sourceInput (D : Input ι) (a : ι) : Input ι := {D with loser := a}

/-- Data at the departing saddle, using the same face coordinates as the target. -/
structure Branch (D : Input ι) where
  invader : ι
  source : Sink (sourceInput D invader)

namespace Branch
variable (B : Branch D)
def Valid : Prop :=
  B.source.Valid ∧ B.invader ≠ D.loser ∧
  (∀ i, B.source.node i < D.cap i) ∧
  0 < D.r B.invader + ∑ j, D.A B.invader j * B.source.node j
instance : Decidable B.Valid := by unfold Valid; infer_instance

theorem node_invader (ok : B.Valid) : B.source.node B.invader = 0 := ok.1.1
theorem diag_invader (ok : B.Valid) : B.source.diag B.invader = 0 := ok.1.2.1

def base (ok : B.Valid) : Box D.upper := ⟨B.source.point,fun i => by
    by_cases hi : i = B.invader
    · subst i; change 0 ≤ (B.source.node B.invader : ℝ); simp [B.node_invader ok]
    · change 0 ≤ (B.source.node i : ℝ)
      exact_mod_cast (ok.1.2.2.2.2.1 i hi).1.le,
  fun i => by change (B.source.node i : ℝ) ≤ (D.cap i : ℝ); exact_mod_cast (ok.2.2.1 i).le⟩

theorem fixed (ok : B.Valid) (M : Model D.field D.upper) (t : ℝ) (ht : 0 ≤ t) :
    M.flow t (B.base ok) = B.base ok := by
  apply Subtype.ext
  symm
  apply M.agrees (fun _ => B.source.point) _ _ rfl t ht
  intro u _
  convert hasDerivAt_const u B.source.point using 1
  funext i
  change B.source.point i * D.rate B.source.point i = 0
  by_cases hi : i = B.invader
  · subst i; simp [Sink.point,B.node_invader ok]
  · apply mul_eq_zero_of_right
    unfold Input.rate Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth Sink.point
    change (D.r i : ℝ) + ∑ j, (D.A i j : ℝ) * (B.source.node j : ℝ) = 0
    exact_mod_cast (show D.r i + ∑ j, D.A i j * B.source.node j = 0 from (ok.1.2.2.2.2.1 i hi).2.2)

theorem past_limit (ok : B.Valid) (M : Model D.field D.upper) (x : ℝ → Box D.upper)
    (law : Evolution M x) {d : ℝ} (hd : 0 < d)
    (floor : ∀ t ≤ 0, ∀ i, i ≠ B.invader → d ≤ (x t).val i)
    (expand : ∀ t ≤ 0, d ≤ D.rate (x t).val B.invader) :
    Tendsto x atBot (𝓝 (B.base ok)) := by
  let a := B.invader
  let u := fun t => (x t).val a
  have du (t : ℝ) : HasDerivAt u (u t * D.rate (x t).val a) t :=
    hasDerivAt_pi.mp (evolution_deriv M law t) a
  have dh (t : ℝ) : HasDerivAt (fun s : ℝ => u s * Real.exp (-d*s))
      (u t * D.rate (x t).val a * Real.exp (-d*t) + u t * (Real.exp (-d*t)*(-d*1))) t :=
    (du t).mul (((hasDerivAt_id t).const_mul (-d)).exp)
  have mono : MonotoneOn (fun s : ℝ => u s * Real.exp (-d*s)) (Iic 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic (0:ℝ)) (f' := _)
      (fun t _ => (dh t).continuousAt.continuousWithinAt) (fun t _ => (dh t).hasDerivWithinAt)
    intro t ht
    have nn := mul_nonneg (mul_nonneg ((x t).property.1 a) (sub_nonneg.mpr (expand t (mem_Iic.mp (interior_subset ht)))))
      (Real.exp_pos (-d*t)).le
    dsimp [u,a] at *
    linarith only [nn]
  have upper : ∀ᶠ t in atBot, u t ≤ u 0 * Real.exp (d*t) := by
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    have h := mono (mem_Iic.mpr ht) (mem_Iic.mpr (le_refl (0:ℝ))) ht
    dsimp only at h
    rw [mul_zero,Real.exp_zero,mul_one,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h
    exact (div_le_iff₀ (Real.exp_pos _)).mp h
  have van : Tendsto u atBot (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hd)).const_mul (u 0))
    (.of_forall fun t => (x t).property.1 a) upper
  have coords (v : Box D.upper) (hv : MapClusterPt v atBot x) :
      v.val a = 0 ∧ ∀ i ≠ a, 0 < v.val i := by
    have co (i : ι) : Continuous (fun v : Box D.upper => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    constructor
    · obtain ⟨U,hu,lim⟩ := mapClusterPt_iff_ultrafilter.mp hv
      exact tendsto_nhds_unique ((co a).continuousAt.tendsto.comp lim) (van.mono_left hu)
    · intro i hi
      apply hd.trans_le
      exact (isClosed_le continuous_const (co i)).mem_of_mapClusterPt hv
        ((eventually_le_atBot (0:ℝ)).mono fun t ht => floor t ht i hi)
  apply isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun _ => mem_univ _)
  intro y _ hy
  exact Subtype.ext (B.source.rigid_limit ok.1 M x atBot (fun t => tendsto_id.atBot_add tendsto_const_nhds)
    (fun s hs => .of_forall fun t => law t s hs) y hy coords)

/-- A complete resident orbit with its specified equilibrium as backward limit
is constant on the resident face. -/
theorem _root_.Maths.LotkaVolterraRelayReduction.CertifiedFace.Sink.resident_endpoint
    (S : Sink D) (h : S.Valid) (M : Model D.field D.upper) (x : ℝ → Box D.upper)
    (law : Evolution M x) (lim : Tendsto (fun t => (x t).val) atBot (𝓝 S.point))
    (positive : ∀ t ≤ 0, ∀ i ≠ D.loser, 0 < (x t).val i)
    (missing : (x 0).val D.loser = 0) : (x 0).val = S.point := by
  let E := fun t => S.energy (x t).val
  have off (t : ℝ) (ht : t ≤ 0) : (x t).val D.loser = 0 := by
    apply le_antisymm _ ((x t).property.1 _)
    apply le_of_not_gt
    intro hp
    have h := D.coordinate_pos M (x t) _ hp (neg_nonneg.mpr ht)
    rw [← law t (-t) (neg_nonneg.mpr ht),add_neg_cancel,missing] at h
    exact lt_irrefl _ h
  let d := fun t => ∑ i, (S.diag i : ℝ)*((x t).val i-S.point i)*D.rate (x t).val i
  have deriv (t : ℝ) (ht : t ≤ 0) : HasDerivAt E (d t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    by_cases hi : i = D.loser
    · subst i; simpa [h.2.1] using (hasDerivAt_const t (0:ℝ))
    · simpa only [mul_assoc] using (coordinateEntropy_derivative (a:=S.point i)
        (hasDerivAt_pi.mp (evolution_deriv M law t) i) (positive t ht i hi)).const_mul (S.diag i : ℝ)
  have hg : 0 < (S.gap : ℝ) := by exact_mod_cast h.2.2.1
  have mono : AntitoneOn E (Iic 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
      (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (deriv t (mem_Iic.mp (interior_subset ht))).hasDerivWithinAt)
    intro t ht
    exact (S.drift h (x t).val (off _ (mem_Iic.mp (interior_subset ht)))).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have low : Tendsto E atBot (𝓝 0) := by
    have term (i : ι) : Tendsto (fun t => (S.diag i : ℝ)*coordinateEntropy (S.point i) ((x t).val i))
        atBot (𝓝 ((S.diag i : ℝ)*coordinateEntropy (S.point i) (S.point i))) := by
      by_cases hi : i = D.loser
      · subst i; simp [h.2.1]
      · have li : Tendsto (fun t => (x t).val i) atBot (𝓝 (S.point i)) :=
          (continuous_apply i).continuousAt.tendsto.comp lim
        have p : 0 < S.point i := by dsimp [Sink.point]; exact_mod_cast (h.2.2.2.2.1 i hi).1
        exact (((li.sub_const _).sub (((li.log p.ne').sub_const _).const_mul _)).const_mul _)
    simpa [E,Sink.energy,coordinateEntropy] using tendsto_finsetSum Finset.univ (fun i _ => term i)
  have van (t : ℝ) (ht : t ≤ 0) : E t = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto low ((eventually_le_atBot t).mono fun s hs => mono (hs.trans ht) ht hs)
    · apply Finset.sum_nonneg
      intro i _
      by_cases hi : i = D.loser
      · subst i; simp [h.2.1]
      · exact mul_nonneg (by exact_mod_cast (h.2.2.2.2.1 i hi).2.1.le)
          (coordinateEntropy_nonneg (by dsimp [Sink.point]; exact_mod_cast (h.2.2.2.2.1 i hi).1)
            (positive t ht i hi))
  have point (t : ℝ) (ht : t < 0) : (x t).val = S.point := by
    have zero : d t = 0 := (deriv t ht.le).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds ht] with u hu using van u hu.le))
    have drift := S.drift h (x t).val (off t ht.le)
    change d t ≤ _ at drift
    rw [zero] at drift
    have allSq : (∑ i, ((x t).val i - S.point i)^2) ≤ 0 := by
      by_contra! pos; linarith [mul_pos hg pos]
    funext i
    have one := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => ((x t).val j-S.point j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans allSq
    nlinarith [sq_nonneg ((x t).val i-S.point i)]
  have cont : Continuous (fun t => (x t).val) :=
    continuous_iff_continuousAt.mpr fun t => (evolution_deriv M law t).continuousAt
  have closed := isClosed_eq cont (continuous_const (y:=S.point))
  exact closure_minimal (fun t (ht : t ∈ Iio (0:ℝ)) => point t ht) closed
    (by rw [closure_Iio]; exact mem_Iic.mpr le_rfl : (0:ℝ) ∈ closure (Iio 0))

/-- A backward orbit in the resident face cannot depart from the source. -/
theorem resident_rigid (ok : B.Valid) (M : Model D.field D.upper)
    (x : ℝ → Box D.upper) (law : Evolution M x) (lim : Tendsto x atBot (𝓝 (B.base ok)))
    (positive : ∀ t ≤ 0, ∀ i ≠ B.invader, 0 < (x t).val i)
    (missing : (x 0).val B.invader = 0) : x 0 = B.base ok :=
  Subtype.ext (B.source.resident_endpoint ok.1 M x law
    (continuous_subtype_val.continuousAt.tendsto.comp lim) positive missing)

/-- The actual face flow has a complete heteroclinic orbit. Every face
coordinate is positive at every finite time. Both endpoint limits are
deduced from the rational certificates. -/
theorem connection_of_conditions (Bok : B.Valid) (ok : D.Conditions) (S : Sink D) (hs : S.Valid)
    (M : Model D.field D.upper) :
    ∃ x : ℝ → Box D.upper, Evolution M x ∧ (∀ t i, 0 < (x t).val i) ∧
      Tendsto x atBot (𝓝 (B.base Bok)) ∧ Tendsto (fun t => (x t).val) atTop (𝓝 S.point) := by
  classical
  let a := B.invader
  let p := B.base Bok
  let : Nonempty ι := ⟨a⟩
  let coeff := fun i : ι => if i = a then D.rate p.val a else p.val i
  have cp (i : ι) : 0 < coeff i := by
    dsimp [coeff]; split
    · change 0 < (D.r a : ℝ) + ∑ j, (D.A a j : ℝ)*(B.source.node j : ℝ)
      exact_mod_cast Bok.2.2.2
    · rename_i ne
      change 0 < (B.source.node i : ℝ)
      exact_mod_cast (Bok.1.2.2.2.2.1 i ne).1
  let d := (Finset.univ.inf' Finset.univ_nonempty coeff)/2
  have hd : 0 < d := half_pos ((Finset.lt_inf'_iff _).mpr fun i _ => cp i)
  have below (i : ι) : d < coeff i := by
    have h := Finset.inf'_le coeff (Finset.mem_univ i)
    dsimp [d] at *; linarith
  have near : ∀ᶠ y : Box D.upper in 𝓝 p, ∀ i : ι,
      d < (if i = a then D.rate y.val a else y.val i) := by
    rw [Filter.eventually_all]
    intro i
    have c : Continuous (fun y : Box D.upper => if i = a then D.rate y.val a else y.val i) := by
      split
      · change Continuous (fun y : Box D.upper => (D.r a : ℝ) + ∑ j, (D.A a j : ℝ) * y.val j)
        exact continuous_const.add (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp continuous_subtype_val))
      · exact (continuous_apply i).comp continuous_subtype_val
    exact c.continuousAt.eventually (eventually_gt_nhds (below i))
  obtain ⟨R,hR,ballprop⟩ := Metric.mem_nhds_iff.mp near
  have diff : S.point ≠ p.val := by
    intro eq
    have ea := congrFun eq a
    have src : p.val a = 0 := by change (B.source.node B.invader : ℝ) = 0; simp [B.node_invader Bok]
    have dest : 0 < S.point a := by dsimp [Sink.point]; exact_mod_cast (hs.2.2.2.2.1 a Bok.2.1).1
    linarith
  let radius := min R (dist S.point p.val) / 2
  have hr : 0 < radius := half_pos (lt_min hR (dist_pos.mpr diff))
  have far : radius < dist S.point p.val := by
    dsimp [radius]; linarith [min_le_right R (dist S.point p.val),dist_pos.mpr diff]
  have small : radius < R := by dsimp [radius]; linarith [min_le_left R (dist S.point p.val)]
  have escape (V : Set (Box D.upper)) (hV : V ∈ 𝓝 p) :
      ∃ z ∈ V, ∃ t ≥ (0:ℝ), radius < dist (M.flow t z) p := by
    obtain ⟨e,he,inside⟩ := Metric.mem_nhds_iff.mp hV
    let b := min (e/2) (D.upper a)
    have hb : 0 < b := lt_min (half_pos he) (by change 0 < (D.cap a : ℝ); exact_mod_cast (ok.caps a).1)
    let z : Box D.upper := ⟨Function.update p.val a b,by
      constructor <;> intro i <;> by_cases hi : i = a
      · subst i; simpa using hb.le
      · simpa [Function.update_of_ne hi] using p.property.1 i
      · subst i; simpa [b] using min_le_right (e/2) (D.upper a)
      · simpa [Function.update_of_ne hi] using p.property.2 i⟩
    have pr : p.val a = 0 := by change (B.source.node B.invader : ℝ) = 0; simp [B.node_invader Bok]
    have distb : dist z p ≤ b := by
      change dist z.val p.val ≤ b
      apply (dist_pi_le_iff hb.le).mpr
      intro i
      by_cases hi : i = a
      · subst i; simp [z,pr,Real.dist_eq,abs_of_pos hb]
      · simp [z,Function.update_of_ne hi,hb.le]
    have zp (i : ι) : 0 < z.val i := by
      by_cases hi : i = a
      · subst i; simpa [z] using hb
      · have h := cp i
        simpa [z,coeff,hi,Function.update_of_ne hi] using h
    have tlim := (S.converges_of_conditions ok hs M z zp).dist (tendsto_const_nhds (x:=p.val))
    obtain ⟨t,out,ht⟩ := (tlim.eventually (eventually_gt_nhds far) |>.and (eventually_ge_atTop (0:ℝ))).exists
    exact ⟨z,inside (distb.trans_lt (by dsimp [b]; linarith [min_le_left (e/2) (D.upper a)])),t,ht,out⟩
  obtain ⟨x,law,stay,exitDist⟩ := exit_history M.flow M.continuous M.zero M.add p (B.fixed Bok M) hr escape
  have bounds (t : ℝ) (ht : t ≤ 0) := ballprop (mem_ball.mpr ((stay t ht).trans_lt small))
  have floor (t : ℝ) (ht : t ≤ 0) (i : ι) (hi : i ≠ a) : d ≤ (x t).val i := by
    simpa [hi] using (bounds t ht i).le
  have expander (t : ℝ) (ht : t ≤ 0) : d ≤ D.rate (x t).val a := by simpa using (bounds t ht a).le
  have past := B.past_limit Bok M x law hd floor expander
  have alive (i : ι) : 0 < (x 0).val i := by
    by_cases hi : i = a
    · subst i
      apply lt_of_le_of_ne ((x 0).property.1 _) _
      intro zero
      have eq := B.resident_rigid Bok M x law past (fun t ht i hi => hd.trans_le (floor t ht i hi)) zero.symm
      rw [eq,dist_self] at exitDist
      exact hr.ne exitDist
    · exact hd.trans_le (floor 0 le_rfl i hi)
  refine ⟨x,law,?_,past,?_⟩
  · intro t i
    rcases le_total 0 t with ht | ht
    · have h := (support_flow M (x 0) i ht).mpr (alive i)
      simpa [← law 0 t ht] using h
    · apply (support_flow M (x t) i (neg_nonneg.mpr ht)).mp
      simpa [← law t (-t) (neg_nonneg.mpr ht)] using alive i
  · apply (S.converges_of_conditions ok hs M (x 0) alive).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa using congrArg Subtype.val (law 0 t ht).symm

theorem connection (Bok : B.Valid) (ok : D.Valid) (S : Sink D) (hs : S.Valid)
    (M : Model D.field D.upper) :
    ∃ x : ℝ → Box D.upper, Evolution M x ∧ (∀ t i, 0 < (x t).val i) ∧
      Tendsto x atBot (𝓝 (B.base Bok)) ∧ Tendsto (fun t => (x t).val) atTop (𝓝 S.point) :=
  B.connection_of_conditions Bok (D.conditions ok) S hs M

end Branch

end
end Maths.LotkaVolterraRelayReduction.CertifiedFace
