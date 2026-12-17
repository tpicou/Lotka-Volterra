import Maths.Counterexample.CycleAttraction
import Maths.SixSpeciesClassification.RealMonomialPersistence

/-! Turning finite saddle inequalities into uniform transverse attraction
for a cycle of arbitrary length in a compact LV semiflow. -/
namespace Maths.LotkaVolterraRelayReduction.CharacteristicAttraction
open Set Filter Topology Function MeasureTheory Maths.Counterexample
open Maths.SixSpeciesClassification.RealMonomialPersistence
open scoped BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Uniform attraction on a neighborhood and Lyapunov stability, on any compact phase space. -/
def CycleStable {Y : Type*} [TopologicalSpace Y] (f : Y → ℝ → Y) (G : Set Y) : Prop :=
  (∃ W : Set Y, IsOpen W ∧ G ⊆ W ∧ ∀ O : Set Y, IsOpen O → G ⊆ O →
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, f x t ∈ O) ∧
  (∀ O : Set Y, IsOpen O → G ⊆ O →
    ∃ V : Set Y, IsOpen V ∧ G ⊆ V ∧ ∀ x ∈ V, ∀ t, 0 ≤ t → f x t ∈ O)

omit [CompactSpace X] in
private theorem budget (rate : X → ℝ) (rateCont : Continuous rate) (path : ℝ → X)
    (hpath : Continuous path) {p q : X} (leftLimit : Tendsto path atBot (𝓝 p))
    (rightLimit : Tendsto path atTop (𝓝 q)) {eps : ℝ}
    (leftBound : rate p < -eps) (rightBound : rate q < -eps) :
    ∃ B : ℝ, ∀ a b : ℝ, a ≤ b → (∫ s in a..b, rate (path s)) ≤ B - eps*(b-a) := by
  let g := fun t => rate (path t)
  have hg : Continuous g := rateCont.comp hpath
  have hb := rateCont.continuousAt.tendsto.comp leftLimit
  have ht := rateCont.continuousAt.tendsto.comp rightLimit
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp ((tendsto_order.mp hb).2 (-eps)
    (by linarith [leftBound]))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (-eps)
    (by linarith [rightBound]))
  let excess := fun t => max (0 : ℝ) (g t + eps)
  have hc : Continuous excess := continuous_const.max (hg.add continuous_const)
  have hcut : (Icc lo hi).indicator excess = excess := by
    funext t
    by_cases h : t ∈ Icc lo hi
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      apply Eq.symm
      change max 0 (g t + eps) = 0
      apply max_eq_left
      by_cases hl : lo ≤ t
      · have h' : hi ≤ t := le_of_not_ge (fun hh => h ⟨hl, hh⟩)
        have hn : g t < -eps := hhi t h'
        linarith
      · have hn : g t < -eps := hlo t (le_of_not_ge hl)
        linarith
  have he : Integrable excess volume := by
    rw [← hcut]
    exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨∫ t, excess t, ?_⟩
  intro a b hab
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hg.add (show Continuous (fun _ : ℝ => eps) from continuous_const)).intervalIntegrable a b)
    (hc.intervalIntegrable a b) (fun t _ => le_max_right (0 : ℝ) (g t + eps))
  change (∫ t in a..b, g t + eps) ≤ (∫ t in a..b, excess t) at h1
  rw [intervalIntegral.integral_add (hg.intervalIntegrable a b)
    (intervalIntegrable_const (c := eps) (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (∫ t in a..b, excess t) ≤ ∫ t, excess t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral he (Eventually.of_forall (fun t => le_max_left _ _))
  change (∫ t in a..b, g t) ≤ _
  linarith

/-- Relative boundary attraction upgrades to asymptotic stability in the
ambient orthant as soon as one positive vector gives strict negative
weighted growth at the nodes. The weights may be arbitrary positive reals. -/
theorem of_boundary {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]
    (F : ℝ → X → X) (cF : Continuous (uncurry F)) (zero : ∀ x, F 0 x = x)
    (add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (v g : ι → X →ᵇ ℝ) (hn : ∀ i x, 0 ≤ v i x)
    (ode : ∀ i x, ∀ t > 0, HasDerivAt (fun u => v i (F u x)) (v i (F t x)*g i (F t x)) t)
    (q : ι → ℝ) (pos : ∀ i, 0 < q i) (node : κ → X) (next : κ → κ)
    (negative : ∀ k, (∑ i, q i * g i (node k)) < 0)
    (edge : κ → ℝ → X) (continuousEdge : ∀ k, Continuous (edge k))
    (source : ∀ k, Tendsto (edge k) atBot (𝓝 (node k)))
    (target : ∀ k, Tendsto (edge k) atTop (𝓝 (node (next k))))
    (translate : ∀ k a t, 0 ≤ t → F t (edge k a) = edge k (t+a))
    (absent : ∀ k a, ∃ i, v i (edge k a) = 0)
    (relative : ∃ B : Set X, IsOpen B ∧ closure (⋃ k, range (edge k)) ⊆ B ∧
      ∀ O : Set X, IsOpen O → closure (⋃ k, range (edge k)) ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ x ∈ B, (∃ i, v i x = 0) → F t x ∈ O) :
    CharacteristicAttraction.CycleStable (fun x t => F t x) (closure (⋃ k, range (edge k))) := by
  classical
  let C := closure (⋃ k,range (edge k))
  let G := fun x => ∑ i, q i * g i x
  have cG : Continuous G := continuous_finsetSum _ fun i _ => continuous_const.mul (g i).continuous
  let e := Finset.univ.inf' Finset.univ_nonempty (fun k => -G (node k)/2)
  have ep : 0 < e := (Finset.lt_inf'_iff _).mpr fun k _ => by dsimp [G]; linarith [negative k]
  have gap (k : κ) : G (node k) < -e := by
    have upper := Finset.inf'_le (fun k => -G (node k)/2) (Finset.mem_univ k)
    dsimp [e]; linarith [negative k,show G (node k) < 0 from negative k]
  choose B hB using fun k => budget G cG (edge k) (continuousEdge k) (source k) (target k) (gap k) (gap (next k))
  let b := Finset.univ.sup' Finset.univ_nonempty B
  let T := (max b 0 + 1)/e
  have ht : 0 < T := div_pos (by linarith [le_max_right b 0]) ep
  let W := fun z => ∫ s in (0:ℝ)..T, G (F s z)
  have cw : Continuous W := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z s => G (F s z)) (μ := volume) (cG.comp (cF.comp continuous_swap)) 0 T
  have hw : C ⊆ W ⁻¹' Iic (-1:ℝ) := by
    apply closure_minimal _ (isClosed_Iic.preimage cw)
    intro x hx
    obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hx
    change (∫ s in (0:ℝ)..T, G (F s (edge k a))) ≤ -1
    have eq : (∫ s in (0:ℝ)..T, G (F s (edge k a))) = ∫ s in (0:ℝ)..T, G (edge k (s+a)) := by
      apply intervalIntegral.integral_congr
      intro t mem
      rw [uIcc_of_le ht.le] at mem
      exact congrArg G (translate k a t mem.1)
    rw [eq,intervalIntegral.integral_comp_add_right (f := fun s => G (edge k s)) a,zero_add]
    have est := hB k a (T+a) (by linarith)
    have enoughTime : e*T = max b 0+1 := by dsimp [T]; field_simp
    have leB : B k ≤ b := Finset.le_sup' B (Finset.mem_univ k)
    linarith [le_max_left b 0]
  let P := value q v
  have cP : Continuous P := continuous_value q pos v
  have Pzero : ∀ x ∈ C, P x = 0 := by
    apply closure_minimal _ (isClosed_eq cP continuous_const)
    intro x hx
    obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hx
    exact (value_eq_zero_iff q pos v hn _).mpr (absent k a)
  have invariant (t : ℝ) (ht0 : 0 ≤ t) : MapsTo (F t) C C := by
    apply Set.MapsTo.closure _ (cF.comp (continuous_const.prodMk continuous_id))
    rintro y hy
    obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨k,t+a,(translate k a t ht0).symm⟩
  have iter (n : ℕ) (x : X) : (F T)^[n] x = F ((n:ℝ)*T) x := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [iterate_succ_apply',ih,Nat.cast_succ,add_mul,one_mul,add T ht.le _ (mul_nonneg (Nat.cast_nonneg _) ht.le)]
  obtain ⟨V,hV,inc,attr⟩ := relative
  have sampling : Tendsto (fun n : ℕ => (n:ℝ)*T) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have compact : IsCompact C := isClosed_closure.isCompact
  obtain ⟨m,hm,U,op,sub,disc⟩ := boundary_attractor_of_contraction
    (F := F T) (cF.comp (continuous_const.prodMk continuous_id)) compact (invariant T ht.le)
    cP (value_nonnegative q v hn) Pzero (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : -(1/2:ℝ) < 0))
    (U := W ⁻¹' Iio (-(1/2:ℝ))) (isOpen_Iio.preimage cw)
    (fun x hx => show W x < -(1/2:ℝ) from lt_of_le_of_lt (show W x ≤ -1 from hw hx) (by norm_num))
    (fun x hx => by
      change value q v (F T x) ≤ _
      rw [evolution F cF zero q v g hn ode T ht.le x,mul_comm (value q v x)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_of_lt hx)) (value_nonnegative q v hn x))
    hV inc (fun O hO hCO => by
      filter_upwards [sampling.eventually (attr O hO hCO)] with n h x hx hz
      rw [iter]; exact h x hx ((value_eq_zero_iff q pos v hn x).mp hz))
  have hsame : (F T)^[m] = fun x => F ((m:ℝ)*T) x := funext (iter m)
  rw [hsame] at disc
  have swapped : Continuous (uncurry (fun x t => F t x)) := cF.comp continuous_swap
  have allTimes := continuous_time_of_sampled_attraction (fun x t => F t x) swapped zero
    (fun x a b ha hb => (add b hb a ha x).symm) compact (fun x hx t ht0 => invariant t ht0 hx)
    (mul_pos (by exact_mod_cast hm) ht) disc
  exact ⟨⟨U,op,sub,allTimes⟩,stable_of_uniform_attraction _ swapped compact op sub
    (fun x hx t ht0 => invariant t ht0 hx) allTimes⟩

end
end Maths.LotkaVolterraRelayReduction.CharacteristicAttraction
