import Maths.SixSpeciesClassification.Hosts.CycleHostReturn
import Maths.SixSpeciesClassification.PerturbedBox
import Maths.SixSpeciesClassification.ContractingWindows

/-! Perturbation of a strict cycle return in the original six-dimensional
population coordinates. Clipping is used only for the continuity test.
The strict upper walls show that every returned state is already in the box. -/
namespace CycleHosts
open Maths.Counterexample Maths.SixSpeciesClassification PerturbedBox
open Maths.LotkaVolterraRelayReduction CertifiedCycle
open Set Filter Topology MeasureTheory
open RelayChain.BoxFlow (Box Model)
noncomputable section

private def orth {U : State} (y : Box U) : Orthant := ⟨y.val,y.property.1⟩

private def clip {U : State} (hu : 0 ≤ U) (z : Orthant) : Box U :=
  ⟨fun i => min (z.val i) (U i),
    fun i => le_min (z.property i) (hu i),fun _ => min_le_right ..⟩

private theorem clip_eq {U : State} (hu : 0 ≤ U) {z : Orthant} (hz : z.val ≤ U) :
    (clip hu z).val = z.val := funext fun i => min_eq_left (hz i)


/-- A strict compact return and a uniform negative window persist under any
fixed direction of interaction perturbation preserving a prescribed point. -/
theorem perturb_return_of_strict_image (A D : Interaction) (r q U : State) (w : Fin 6 → ℕ)
    (pos : ∀ i, 0 < U i) (walls : ∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita A r x i < 0)
    (m : Model (fun z i => z i * perCapita A r z i) U)
    (L : Set (Box U)) (cL : IsCompact L) (T b : ℝ) (hT : 0 < T) (hb : b < 0)
    (start : ∃ z ∈ L, ∀ i, 0 < z.val i) (upper : ∀ z ∈ L, ∀ i, (m.flow T z).val i < U i)
    (ret : ∀ y ∈ L, m.flow T y ∈ _root_.interior L ∧
      (∫ t in (0:ℝ)..T, ∑ i, (w i : ℝ) * perCapita A r (m.flow t y).val i) < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ¬ Maths.LotkaVolterra.Permanent (matrix A D s) (intrinsicAt r q D s) := by
  have nn : 0 ≤ U := fun i => (pos i).le
  obtain ⟨z,hz,hp⟩ := start
  obtain ⟨F⟩ := family A D r q U pos walls
  let path := fun (s t : ℝ) (y : Box U) => F.flow s t (orth y)
  have co : Continuous (orth (U:=U)) := continuous_subtype_val.subtype_mk _
  have cp : Continuous (fun p : (ℝ × Box U) × ℝ => path p.1.1 p.2 p.1.2) :=
    F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (co.comp (continuous_snd.comp continuous_fst))))
  let R := fun p : ℝ × Box U => path p.1 T p.2
  have cR : Continuous R := cp.comp (continuous_id.prodMk continuous_const)
  let V := fun p : ℝ × Box U => ∫ t in (0:ℝ)..T,
    ∑ i, (w i : ℝ) * rate A D r q p.1 (path p.1 t p.2).val i
  have cV : Continuous V := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    let f := fun p : (ℝ × Box U) × ℝ => (path p.1.1 p.2 p.1.2).val
    have cv : Continuous f := continuous_subtype_val.comp cp
    change Continuous (fun p : (ℝ × Box U) × ℝ => ∑ i, (w i : ℝ) * rate A D r q p.1.1 (f p) i)
    unfold rate perCapita PerturbedBox.matrix intrinsicAt
    fun_prop
  have zero (y : Box U) (t : ℝ) (ht : 0 ≤ t) : (path 0 t y).val = (m.flow t y).val := by
    have cont := continuous_subtype_val.comp (m.continuous.comp (continuous_id.prodMk (continuous_const (y:=y))))
    obtain ⟨x,sol,eq⟩ := Maths.LotkaVolterra.extend_forward (A:=A) (r:=r) cont.continuousOn
      (fun u h => hasDerivAt_pi.mp (m.deriv y u h))
    have init : x 0 = y.val := (eq 0 le_rfl).trans (congrArg Subtype.val (m.zero y))
    apply Eq.trans _ (eq t ht)
    apply F.agrees ⟨le_rfl,F.radius_pos.le⟩ (orth y) y.property.2 x init _ t ht
    rw [show matrix A D 0 = A by funext i j; simp [PerturbedBox.matrix],
      show intrinsicAt r q D 0 = r by funext i; simp [intrinsicAt]]
    exact sol
  have cClip : Continuous (clip nn) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).min continuous_const
  let top := ⋂ i : Fin 6, {p : ℝ × Box U | (R p).val i < U i}
  have opTop : IsOpen top := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp (continuous_subtype_val.comp cR)) continuous_const
  let O := (clip nn ∘ R) ⁻¹' _root_.interior L ∩ top ∩ {p | V p < b}
  have op : IsOpen O := ((isOpen_interior.preimage (cClip.comp cR)).inter opTop).inter
    (isOpen_lt cV continuous_const)
  have good := uniform_open (p := (0:ℝ)) cL op (by
    intro y hy
    obtain ⟨back,decay⟩ := ret y hy
    have same := zero y T hT.le
    have bound : (R (0,y)).val ≤ U := same ▸ (m.flow T y).property.2
    refine ⟨⟨?_,mem_iInter.mpr fun i => ?_⟩,?_⟩
    · change clip nn (R (0,y)) ∈ _root_.interior L
      rwa [show clip nn (R (0,y)) = m.flow T y from Subtype.ext ((clip_eq nn bound).trans same)]
    · change (path 0 T y).val i < U i
      rw [same]
      exact upper y hy i
    · apply lt_of_eq_of_lt _ decay
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      simp only [zero y t ht.1,rate_eq,zero_mul,add_zero])
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Icc 0 F.radius := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds F.radius_pos),
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with s hs hp using ⟨le_of_lt hp,le_of_lt hs⟩
  filter_upwards [good.filter_mono nhdsWithin_le_nhds,near] with s hs small
  apply ContractingWindows.not_permanent w (Subtype.val '' L) ⟨z.val,⟨z,hz,rfl⟩,hp⟩ hT
    (c := b) hb
  rintro x sol ⟨y,hy,init⟩ _
  obtain ⟨⟨back,upper⟩,neg⟩ := hs y hy
  have agrees := F.agrees small (orth y) y.property.2 x init.symm sol
  have bound (i : Fin 6) : (R (s,y)).val i ≤ U i := (show _ < _ from mem_iInter.mp upper i).le
  refine ⟨⟨clip nn (R (s,y)),interior_subset back,(clip_eq nn bound).trans (agrees T hT.le)⟩,?_⟩
  apply le_of_eq_of_le _ (show V (s,y) < _ from neg).le
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT.le] at ht
  change (∑ i, (w i : ℝ) * rate A D r q s (x t) i) = _
  rw [← agrees t ht.1]


/-- A compact region strictly below the caps satisfies the endpoint condition. -/
theorem perturb_return (A D : Interaction) (r q U : State) (w : Fin 6 → ℕ)
    (pos : ∀ i, 0 < U i) (walls : ∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita A r x i < 0)
    (m : Model (fun z i => z i * perCapita A r z i) U)
    (L : Set (Box U)) (cL : IsCompact L) (T b : ℝ) (hT : 0 < T) (hb : b < 0)
    (start : ∃ z ∈ L, ∀ i, 0 < z.val i) (upper : ∀ z ∈ L, ∀ i, z.val i < U i)
    (ret : ∀ y ∈ L, m.flow T y ∈ _root_.interior L ∧
      (∫ t in (0:ℝ)..T, ∑ i, (w i : ℝ) * perCapita A r (m.flow t y).val i) < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ¬ Maths.LotkaVolterra.Permanent (matrix A D s) (intrinsicAt r q D s) :=
  perturb_return_of_strict_image A D r q U w pos walls m L cL T b hT hb start
    (fun y hy => upper _ (interior_subset (ret y hy).1)) ret

variable {m k : ℕ} [NeZero k]

abbrev coefficients (C : Packet 6 m k) : Interaction := fun i j => (C.A i j : ℝ)
abbrev intrinsicRates (C : Packet 6 m k) : State := fun i => (C.r i : ℝ)

/-- A certified six-species attracting cycle with strict cap and node margins
is an obstruction under sufficiently small equilibrium-preserving fillings. -/
theorem cycle_perturbed_failure (C : Packet 6 m k) (G : Geometry 6 k)
    (cycle : G.Conclusion C) (caps : (G.ambient C).Caps)
    (strictCaps : ∀ i, (G.ambient C).capRate i < 0) (w : Fin 6 → ℕ)
    (negative : ∀ a, (∑ i, (w i : ℚ) * (C.r i + ∑ j, C.A i j * C.node a j)) < 0)
    (D : Interaction) (q : State) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ¬ Maths.LotkaVolterra.Permanent (matrix (coefficients C) D s)
      (intrinsicAt (intrinsicRates C) q D s) := by
  obtain ⟨⟨M⟩,result⟩ := cycle
  obtain ⟨p,pval,e,law,_,past,future,_,top,stable,basin⟩ := result M
  let U := (G.ambient C).upper
  let X := Geometry.Space C G
  let g := fun z : X => ∑ i, (w i : ℝ) * perCapita (coefficients C) (intrinsicRates C) z.val i
  have cg : Continuous g := continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)))
  have rateNode (a) : g (p a) < 0 := by
    dsimp [g,perCapita]
    simp_rw [pval]
    exact_mod_cast negative a
  have cont (a) : Continuous (e a) := (continuous_iff_continuousAt.mpr
    (fun t => (CertifiedFace.evolution_deriv M (law a) t).continuousAt)).subtype_mk _
  let O := {z : X | ∀ i, z.val i < U i}
  have op : IsOpen O := by
    dsimp [O]; simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  obtain ⟨N,T,cN,hT,inc,upper,ret⟩ := strict_return M.flow M.continuous M.add g cg p (fun a => a+1)
    rateNode e cont past future (fun a u t ht => by simpa [add_comm] using (law a u t ht).symm) stable O op top
  obtain ⟨V,_,⟨z,hz⟩,pos,attract,_⟩ := basin
  let y : X := ⟨z,fun i => (pos z hz i).1.le,fun i => (pos z hz i).2.le⟩
  obtain ⟨t,hit,ht⟩ := ((attract (_root_.interior N) isOpen_interior inc).and (eventually_ge_atTop (0:ℝ))).exists
  have start : ∃ y ∈ N, ∀ i, 0 < y.val i := ⟨M.flow t y,interior_subset (hit y hz),
    fun i => (CertifiedFace.support_flow M y i ht).mpr (pos z hz i).1⟩
  apply perturb_return (coefficients C) D (intrinsicRates C) q U w _ _ M N cN T (-(1/4:ℝ)) hT
    (by norm_num) start upper ret
  · intro i
    change 0 < ((G.ambient C).cap i : ℝ)
    exact_mod_cast (caps i).1
  · intro z h i eq
    exact ((G.ambient C).rate_at_cap z h i eq).trans_lt (by exact_mod_cast strictCaps i)

end
end CycleHosts
