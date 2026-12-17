import Maths.SixSpeciesClassification.Hosts.C1Macro
import Maths.SixSpeciesClassification.Hosts.C1RatioTracking

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology MotifHosts RelayHosts SupportCharts
open Clone.M4 (projection)
noncomputable section
set_option maxHeartbeats 1200000

structure ReturnWindow (H : Interaction) where
  U : State
  K : Set (Box U)
  T : ℝ
  hT : 0 < T
  M : ℝ
  m : ℝ
  hm : 0 < m
  δ : ℝ
  hδ : 0 < δ
  start : ∃ y ∈ K, (∀ i, 0 < y.val i) ∧ diagonalLift y.val ∈ cube M ∧ Rich m (diagonalLift y.val)
  step : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ K, ∀ u : ℝ, |u| < δ → ∀ x : ℝ → State,
    Solution (matrix H s) (rates H s) x → x 0 = inflate u y.val →
    (∀ t ∈ Icc 0 T, x t ∈ cube M ∧ Rich m (x t)) ∧
    (∃ y' ∈ K, ∃ d : ℝ, project (x T) d = y'.val) ∧
    ContractingWindows.window (matrix H s) (rates H s) physicalWeights x T ≤ -(1/2:ℝ)*T

private theorem rich_of_lt (z : State) {m : ℝ} (h : m < richness z) : Rich m z := by
  rcases lt_max_iff.mp h with h|h
  · exact Or.inl h
  · obtain ⟨a,bc⟩ := lt_min_iff.mp h
    exact Or.inr ⟨a.le,(lt_min_iff.mp bc).1.le,(lt_min_iff.mp bc).2.le⟩

private def input {U : State} (u : ℝ) (y : Box U) : Orthant :=
  ⟨inflate u y.val,fun i => by by_cases h : i=3
                               · simpa [inflate,h] using mul_nonneg (Real.exp_pos u).le (y.property.1 3)
                               · simpa [inflate,h,diagonalLift] using y.property.1 (projection i).castSucc⟩

private def clip {U : State} (hu : 0 ≤ U) (z : State) : Box U :=
  ⟨fun i => min (max 0 (z i)) (U i),fun i => le_min (le_max_left ..) (hu i),fun _ => min_le_right ..⟩

private theorem clip_id {U z : State} (hu : 0 ≤ U) (hz : z ∈ Icc 0 U) : (clip hu z).val = z := by
  funext i; exact (congrArg (fun v : ℝ => min v (U i)) (max_eq_right (hz.1 i))).trans (min_eq_left (hz.2 i))

private theorem anchor {U V : State} (H : Interaction) (model : Flow modelData U)
    (F : PerturbedBox.Family A (direction H) r (point 53) V) (y : Box U)
    (cap : diagonalLift y.val ≤ V) (t : ℝ) (ht : 0 ≤ t) :
    (F.flow 0 t (input 0 y)).val = diagonalLift (model.flow t y).val := by
  have cont := continuous_subtype_val.comp (model.continuous.comp (continuous_id.prodMk (continuous_const (y:=y))))
  obtain ⟨p,ps,pe⟩ := Maths.LotkaVolterra.extend_forward (A:=parent.A) (r:=parent.r) cont.continuousOn
    (fun v hv => hasDerivAt_pi.mp (model.deriv y v hv))
  let x := fun v => diagonalLift (p v)
  have sol : Solution A r x := by
    intro v hv i
    change HasDerivAt _ (_ * perCapita A r (diagonalLift (p v)) i) v
    rw [growth_diagonal]
    exact ps v hv (projection i).castSucc
  have init : x 0 = (input 0 y).val := by
    change diagonalLift (p 0) = inflate 0 y.val
    rw [inflate_zero]; exact congrArg diagonalLift ((pe 0 le_rfl).trans (congrArg Subtype.val (model.zero y)))
  have eq := F.agrees ⟨le_rfl,F.radius_pos.le⟩ (input 0 y) (by simpa only [input,inflate_zero] using cap)
    x init (by
      rw [show PerturbedBox.matrix A (direction H) 0 = A by funext i j; simp [PerturbedBox.matrix],
        show PerturbedBox.intrinsicAt r (point 53) (direction H) 0 = r by funext i; simp [PerturbedBox.intrinsicAt]]
      exact sol) t ht
  exact eq.trans (congrArg diagonalLift (pe t ht))

theorem exists_window (H : Interaction) : Nonempty (ReturnWindow H) := by
  obtain ⟨U,hu,walls,⟨model⟩⟩ := actual_box modelData
  obtain ⟨K,T,cK,hT,start,rich,ret⟩ := rich_strict_strip modelData hu model
  have nn : 0 ≤ U := fun i => zero_le_one.trans (hu i)
  let I := Icc (0:ℝ) T
  have compact : IsCompact (K ×ˢ I) := cK.prod isCompact_Icc
  let base := fun (p : Box U × ℝ) => diagonalLift (model.flow p.2 p.1).val
  have cb : Continuous base := continuous_pi fun i => ((continuous_apply (projection i).castSucc).comp continuous_subtype_val).comp
    (model.continuous.comp (continuous_snd.prodMk continuous_fst))
  have cr : Continuous richness := by unfold richness; fun_prop
  obtain ⟨l,hl,lb⟩ := compact_lower compact (cr.comp cb).continuousOn (by
    intro p hp
    apply macro_rich
    rw [supp_flow modelData model hp.2.1]
    exact (score_pos p.1).mp (rich p.1 hp.1))
  let m := l/2
  have hm : 0 < m := half_pos hl
  let M := (∑ i, U i)+1
  have upper (y : Box U) (i : Fin 6) : diagonalLift y.val i < M := by
    have cap := Finset.single_le_sum (f:=U) (fun j _ => nn j) (Finset.mem_univ (projection i).castSucc)
    exact (y.property.2 _).trans_lt (by dsimp [M]; linarith)
  obtain ⟨V,hV,wallV⟩ := physical_cap (fun i => diagonalLift U i+1)
  have cap (y : Box U) (i : Fin 6) : diagonalLift y.val i < V i :=
    ((y.property.2 (projection i).castSucc).trans_lt (lt_add_one _)).trans_le (hV i).2
  obtain ⟨F⟩ := PerturbedBox.family A (direction H) r (point 53) V (fun i => (hV i).1) wallV
  let path := fun (v : ℝ × ℝ) (y : Box U) (t : ℝ) => (F.flow v.1 t (input v.2 y)).val
  have ci : Continuous (fun p : ℝ × Box U => input p.1 p.2) :=
    (inflate_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have cp : Continuous (fun p : (ℝ × ℝ) × (Box U × ℝ) => path p.1 p.2.1 p.2.2) :=
    continuous_subtype_val.comp (F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (ci.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))))))
  have ref (y : Box U) (t : ℝ) (ht : 0 ≤ t) : path (0,0) y t = diagonalLift (model.flow t y).val :=
    anchor H model F y (fun i => (cap y i).le) t ht
  let sweep := {p : (ℝ × ℝ) × (Box U × ℝ) | m < richness (path p.1 p.2.1 p.2.2)} ∩
    ⋂ i : Fin 6, {p | path p.1 p.2.1 p.2.2 i < M}
  have os : IsOpen sweep := (isOpen_lt continuous_const (cr.comp cp)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp cp) continuous_const)
  have nearSweep := PerturbedBox.uniform_open (p:=((0,0):ℝ × ℝ)) compact os (by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    refine ⟨?_,mem_iInter.mpr fun i => ?_⟩
    · change m < richness (path (0,0) y t)
      rw [ref y t ht.1]; exact (half_lt_self hl).trans_le (lb (y,t) ⟨hy,ht⟩)
    · change path (0,0) y t i < M; rw [ref y t ht.1]; exact upper _ _)
  let post := fun (p : (ℝ × ℝ) × Box U) => project (path p.1 p.2 T) ((model.flow T p.2).val 5)
  have endc : Continuous (fun p : (ℝ × ℝ) × Box U => path p.1 p.2 T) :=
    cp.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have cpost : Continuous post := project_cont.comp (endc.prodMk (((continuous_apply 5).comp continuous_subtype_val).comp
    (model.continuous.comp (continuous_const.prodMk continuous_snd))))
  have pre (y : Box U) : post ((0,0),y) = (model.flow T y).val := by
    dsimp only [post]; rw [ref y T hT.le,projection_lift]
  have postnn (v : ℝ × ℝ) (y : Box U) : 0 ≤ post (v,y) := by
    intro i; refine Fin.lastCases ((model.flow T y).property.1 5) (fun j => ?_) i
    simp only [post,project,Fin.lastCases_castSucc,Pi.zero_apply,path]
    exact (F.flow v.1 T (input v.2 y)).property (pick j)
  have cc : Continuous (clip nn) := (continuous_pi fun i => (continuous_const.max (continuous_apply i)).min continuous_const).subtype_mk _
  let W := fun p : (ℝ × ℝ) × Box U => ∫ t in (0:ℝ)..T,
    ∑ i, (physicalWeights i : ℝ)*perCapita (matrix H p.1.1) (rates H p.1.1) (path p.1 p.2 t) i
  have cW : Continuous W := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have cpath : Continuous (fun p : ((ℝ × ℝ) × Box U) × ℝ => path p.1.1 p.1.2 p.2) :=
      cp.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    unfold perCapita matrix rates; fun_prop
  let good := ((clip nn ∘ post) ⁻¹' _root_.interior K ∩ {p | W p < -(1/2:ℝ)*T}) ∩
    (⋂ i : Fin 6, {p | post p i < U i}) ∩
    ⋂ i : Fin 6, {p : (ℝ × ℝ) × Box U | (input p.1.2 p.2).val i < V i}
  have og : IsOpen good := (((isOpen_interior.preimage (cc.comp cpost)).inter (isOpen_lt cW continuous_const)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp cpost) continuous_const)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt (((continuous_apply i).comp continuous_subtype_val).comp
      (ci.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) continuous_const)
  have nearGood := PerturbedBox.uniform_open (p:=((0,0):ℝ × ℝ)) cK og (by
    intro y hy
    have back := ret y hy
    refine ⟨⟨⟨?_,?_⟩,mem_iInter.mpr fun i => ?_⟩,mem_iInter.mpr fun i => ?_⟩
    · change clip nn (post ((0,0),y)) ∈ _root_.interior K
      rw [pre,show clip nn (model.flow T y).val = model.flow T y from Subtype.ext (clip_id nn (model.flow T y).property)]
      exact back.1
    · apply lt_of_eq_of_lt _ back.2
      apply intervalIntegral.integral_congr; intro t ht
      rw [uIcc_of_le hT.le] at ht
      dsimp only
      rw [ref y t ht.1,observable_apply]
      rw [show matrix H 0 = A by ext i j; simp [matrix],show rates H 0 = r by funext i; simp [rates]]
      exact weighted_diagonal (model.flow t y).val
    · change post ((0,0),y) i < U i
      rw [pre]
      apply lt_of_le_of_ne ((model.flow T y).property.2 i)
      intro eq
      have mx : IsLocalMax (fun t => (model.flow t y).val i) T :=
        Eventually.of_forall fun t => ((model.flow t y).property.2 i).trans_eq eq.symm
      have zero := mx.hasDerivAt_eq_zero (hasDerivAt_pi.mp (model.deriv y T hT) i)
      exact (mul_neg_of_pos_of_neg (eq.symm ▸ zero_lt_one.trans_le (hu i)) (walls _ (model.flow T y).property i eq)).ne zero
    · change inflate 0 y.val i < V i; rw [inflate_zero]; exact cap y i)
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (nearGood.and nearSweep)
  refine ⟨⟨U,K,T,hT,M,m,hm,δ,hδ,?_,?_⟩⟩
  · obtain ⟨y,hy,hp⟩ := start
    refine ⟨y,hy,hp,⟨fun i => (hp _).le,fun i => (upper y i).le⟩,rich_of_lt _ ?_⟩
    have b := lb (y,0) ⟨hy,le_rfl,hT.le⟩
    change l ≤ richness (diagonalLift (model.flow 0 y).val) at b
    rw [model.zero] at b
    exact (half_lt_self hl).trans_le b
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds F.radius_pos)]
      with s hs ds rad y hy u du x sol init
    change 0 < s at hs
    have conditions := ball (show (s,u) ∈ Metric.ball ((0,0):ℝ × ℝ) δ by
      simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_of_pos hs] using And.intro ds du)
    have ok := conditions.1 y hy
    have actual (t : ℝ) (ht : 0 ≤ t) : path (s,u) y t = x t :=
      F.agrees ⟨hs.le,rad.le⟩ (input u y) (fun i => (mem_iInter.mp ok.2 i).le) x init
        (by rw [← rates_eq_family]; exact sol) t ht
    refine ⟨?_,?_,?_⟩
    · intro t ht
      have hits := conditions.2 (y,t) ⟨hy,ht⟩
      rw [← actual t ht.1]
      exact ⟨⟨(F.flow s t (input u y)).property,fun i => (mem_iInter.mp hits.2 i).le⟩,rich_of_lt _ hits.1⟩
    · refine ⟨clip nn (post ((s,u),y)),interior_subset ok.1.1.1,(model.flow T y).val 5,?_⟩
      rw [clip_id nn ⟨postnn _ _,fun i => (mem_iInter.mp ok.1.2 i).le⟩,← actual T hT.le]
    · apply le_of_eq_of_le _ ok.1.1.2.le
      apply intervalIntegral.integral_congr; intro t ht
      rw [uIcc_of_le hT.le] at ht
      dsimp only
      rw [actual t ht.1]; rfl

end
end C1Hosts
