import Maths.LotkaVolterraObstructions.Semiflow
import Mathlib.Topology.Ultrafilter

/-! Compact first-exit construction for the relay semiflow and other
continuous semiflows. A single ultrafilter synchronizes all translated times. -/

namespace RelayChain.FirstExit
open Set Filter Topology Metric
noncomputable section

variable {X : Type*} [MetricSpace X]

/-- A trajectory that starts near a fixed point, eventually crosses a sphere,
and remains in a common compact set gives a complete orbit touching that
sphere. The closed ball contains the entire negative half of the orbit. -/
theorem compact_first_exit {F : ℝ → X → X} (hc : Continuous (Function.uncurry F))
    (add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ z, F (s+t) z = F t (F s z))
    {a : X} (fixed : ∀ t ≥ 0, F t a = a) {r : ℝ} (hr : 0 < r)
    {K : Set X} (hK : IsCompact K)
    (escape : ∀ V ∈ 𝓝 a, ∃ z ∈ V, (∀ t ≥ 0, F t z ∈ K) ∧ ∃ t ≥ 0, r ≤ dist (F t z) a) :
    ∃ x : ℝ → X, (∀ t, x t ∈ K) ∧ (∀ t, ∀ s ≥ 0, x (t+s) = F s (x t)) ∧
      dist (x 0) a = r ∧ ∀ t ≤ 0, dist (x t) a ≤ r := by
  have one (n : ℕ) : ∃ z : X, ∃ T : ℝ, (n:ℝ) ≤ T ∧ (∀ t ≥ 0, F t z ∈ K) ∧
      dist (F T z) a = r ∧ ∀ t ∈ Icc 0 T, dist (F t z) a ≤ r := by
    let W := {p : ℝ × X | dist (F p.1 p.2) a < r}
    have wo : IsOpen W := isOpen_lt (hc.dist continuous_const) continuous_const
    have sub : Icc (0:ℝ) (n:ℝ) ×ˢ ({a} : Set X) ⊆ W := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      have eq : z = a := hz
      simpa [W,eq,fixed t ht.1] using hr
    obtain ⟨U,V,_,hV,hU,hVa,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton wo sub
    obtain ⟨z, hz, hbox, Tout, hTout, hout⟩ := escape V (hV.mem_nhds (hVa (mem_singleton a)))
    let d := fun t => dist (F t z) a
    have cd : Continuous d := (hc.comp (continuous_id.prodMk continuous_const)).dist continuous_const
    have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) n) : d t < r := @hUV (t,z) ⟨hU ht,hz⟩
    let S := Ici 0 ∩ {t | r ≤ d t}
    have closed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const cd)
    have nonempty : S.Nonempty := ⟨Tout,hTout,hout⟩
    have lower : BddBelow S := ⟨0, fun _ hs => hs.1⟩
    let T := sInf S
    have hm : T ∈ S := closed.csInf_mem nonempty lower
    have hmin {s : ℝ} (hs : s ∈ S) : T ≤ s := csInf_le lower hs
    have hn : (n:ℝ) ≤ T := by
      by_contra! h
      exact (not_lt_of_ge hm.2) (inside T ⟨hm.1,h.le⟩)
    have d0 : d 0 < r := inside 0 ⟨le_rfl,Nat.cast_nonneg n⟩
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hm.1 cd.continuousOn (show r ∈ Icc (d 0) (d T) from ⟨d0.le,hm.2⟩)
    have hsT := le_antisymm hs.2 (hmin ⟨hs.1,he.ge⟩)
    have hTval : d T = r := hsT ▸ he
    refine ⟨z,T,hn,hbox,hTval,fun t ht => ?_⟩
    by_contra! h
    exact (ne_of_gt h) ((le_antisymm ht.2 (hmin ⟨ht.1,h.le⟩)) ▸ hTval)
  choose z T hT hb hval hbefore using one
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have Tlim : Tendsto T (l : Filter ℕ) atTop :=
    ((tendsto_atTop_mono hT tendsto_natCast_atTop_atTop).mono_left hl)
  let y := fun (t : ℝ) (n : ℕ) => F (T n+t) (z n)
  have eventuallyTime (t : ℝ) : ∀ᶠ n in (l : Filter ℕ), 0 ≤ T n+t := by
    filter_upwards [Tlim.eventually_ge_atTop (-t)] with n hn
    linarith
  have limit (t : ℝ) : ∃ w ∈ K, Tendsto (y t) (l : Filter ℕ) (𝓝 w) := by
    have memK : K ∈ (l.map (y t) : Filter X) := by
      rw [Ultrafilter.coe_map, mem_map]
      filter_upwards [eventuallyTime t] with n hn using hb n _ hn
    exact hK.ultrafilter_le_nhds (l.map (y t)) (le_principal_iff.mpr memK)
  choose x hxK hx using limit
  refine ⟨x,hxK,?_,?_,?_⟩
  · intro t s hs
    have hscont : Continuous (F s) := hc.comp (continuous_const.prodMk continuous_id)
    apply tendsto_nhds_unique (hx (t+s))
    apply ((hscont.continuousAt.tendsto).comp (hx t)).congr'
    filter_upwards [eventuallyTime t] with n hn
    simpa [y, add_assoc] using (add (T n+t) hn s hs (z n)).symm
  · have lim := (hx 0).dist (tendsto_const_nhds (x := a))
    apply tendsto_nhds_unique lim
    exact tendsto_const_nhds.congr (fun n => by simpa [y] using (hval n).symm)
  · intro t ht
    apply le_of_tendsto ((hx t).dist (tendsto_const_nhds (x := a)))
    filter_upwards [eventuallyTime t] with n hn
    exact hbefore n _ ⟨hn,by linarith⟩

end
end RelayChain.FirstExit

#print axioms RelayChain.FirstExit.compact_first_exit
