import Maths.LotkaVolterraObstructions.Branch

/-! Compactness of shifted orbits of the actual relay semiflow, with closed
conditions at each time. This also gives uniform capture of first exits. -/
namespace RelayChain.NodeCapture
open Family Set Filter Metric Topology
noncomputable section

abbrev center (m : ℕ) (k : Fin 4) : Orthant m := ⟨node m k,node_nonnegative m k⟩
abbrev Evolution {m : ℕ} (x : ℝ → Orthant m) := ∀ t, ∀ s ≥ 0, x (t+s) = flow s (x t)

theorem compact_ball {m : ℕ} (p : Orthant m) (r : ℝ) : IsCompact (closedBall p r) := by
  have emb : Topology.IsClosedEmbedding (@Subtype.val (State m) (fun z => 0 ≤ z)) :=
    (isClosed_Ici (a:=(0:State m))).isClosedEmbedding_subtypeVal
  exact emb.isCompact_preimage (isCompact_closedBall p.val r)

theorem compact_shift {m : ℕ} {z : ℕ → Orthant m} {T : ℕ → ℝ} (htop : Tendsto T atTop atTop)
    {K : Set (Orthant m)} (hK : IsCompact K) (bounded : ∀ n, ∀ t ≥ 0, flow t (z n) ∈ K)
    (A : ℝ → Set (Orthant m)) (closed : ∀ t, IsClosed (A t))
    (admissible : ∀ t, ∀ᶠ n in atTop, flow (T n+t) (z n) ∈ A t) :
    ∃ x : ℝ → Orthant m, Evolution x ∧ ∀ t, x t ∈ A t := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have src : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let w := fun t n => flow (T n+t) (z n)
  have time (t : ℝ) : ∀ᶠ n in (l : Filter ℕ), 0 ≤ T n+t := by
    filter_upwards [(htop.eventually_ge_atTop (-t)).filter_mono src] with n hn
    linarith
  have limit (t : ℝ) : ∃ a ∈ K, Tendsto (w t) (l : Filter ℕ) (𝓝 a) := by
    have mem : K ∈ (l.map (w t) : Filter (Orthant m)) := by
      rw [Ultrafilter.coe_map,mem_map]
      filter_upwards [time t] with n hn using bounded n _ hn
    exact hK.ultrafilter_le_nhds (l.map (w t)) (le_principal_iff.mpr mem)
  choose x _ hx using limit
  refine ⟨x,?_,fun t => (closed t).mem_of_tendsto (hx t) ((admissible t).filter_mono src)⟩
  intro t s hs
  have cs : Continuous (flow s : Orthant m → Orthant m) := continuous_flow.comp (continuous_const.prodMk continuous_id)
  apply tendsto_nhds_unique (hx (t+s))
  apply (cs.continuousAt.tendsto.comp (hx t)).congr'
  filter_upwards [time t] with n hn
  simpa [w,add_assoc] using (flow_add hn hs (z n)).symm

private theorem common_box {m : ℕ} (a : Orthant m) :
    ∃ K : Set (Orthant m), IsCompact K ∧
      ∀ z ∈ ball a 1, ∀ t ≥ 0, flow t z ∈ K := by
  let B := max 3 (‖a.val‖+1)
  have emb : Topology.IsClosedEmbedding (@Subtype.val (State m) (fun z => 0 ≤ z)) :=
    (isClosed_Ici (a:=(0:State m))).isClosedEmbedding_subtypeVal
  refine ⟨Subtype.val ⁻¹' Icc 0 (upper m B),emb.isCompact_preimage isCompact_Icc,?_⟩
  intro z hz t ht
  have hv : dist z.val a.val < 1 := hz
  rw [dist_eq_norm] at hv
  have hn : max 3 ‖z.val‖ ≤ B := max_le (le_max_left ..)
    ((by linarith [norm_sub_norm_le z.val a.val] : ‖z.val‖ ≤ ‖a.val‖+1).trans (le_max_right ..))
  change (flow t z).val ∈ Icc 0 (upper m B)
  rw [flow_val ht]
  exact ⟨(orbit_box z ht).1,(orbit_box z ht).2.trans (Branch.upper_mono hn)⟩

/-- First exit capture on a closed invariant set D. -/
theorem stays_or_exit_on {m : ℕ} (k : Fin 4) {r : ℝ} (hr : 0 < r)
    {D : Set (Orthant m)} (hD : IsClosed D) (inv : ∀ z ∈ D, ∀ t ≥ 0, flow t z ∈ D)
    (W : Set (Orthant m)) (hW : IsOpen W)
    (capture : ∀ x : ℝ → Orthant m, Evolution x → (∀ t, x t ∈ D) →
      (∀ t ≤ 0, dist (x t) (center m k) ≤ r) → dist (x 0) (center m k) = r → x 0 ∈ W) :
    ∃ V : Set (Orthant m), IsOpen V ∧ center m k ∈ V ∧ ∀ z ∈ V, z ∈ D →
      (∀ t ≥ 0, dist (flow t z) (center m k) ≤ r) ∨
      ∃ T ≥ (0:ℝ), (∀ t ∈ Icc 0 T, dist (flow t z) (center m k) ≤ r) ∧
        dist (flow T z) (center m k) = r ∧ flow T z ∈ W := by
  let a := center m k
  have stat := Branch.fixed a (node_equilibrium m k)
  obtain ⟨K,hK,hbox⟩ := common_box a
  by_contra! h
  have one (n : ℕ) : ∃ z ∈ ball a 1, z ∈ D ∧ ∃ T : ℝ, (n:ℝ) ≤ T ∧
      (∀ t ∈ Icc 0 T, dist (flow t z) a ≤ r) ∧ dist (flow T z) a = r ∧ flow T z ∉ W := by
    have openSet : IsOpen {p : ℝ × Orthant m | dist (flow p.1 p.2) a < r} :=
      isOpen_lt (continuous_flow.dist continuous_const) continuous_const
    have sub : Icc (0:ℝ) (n:ℝ) ×ˢ ({a}:Set (Orthant m)) ⊆ {p : ℝ × Orthant m | dist (flow p.1 p.2) a < r} := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      have eq : z=a := hz
      simpa [eq,stat t ht.1] using hr
    obtain ⟨U,V,_,hV,hU,hVa,cover⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton openSet sub
    obtain ⟨z,⟨hz,hb⟩,hzD,⟨out,hout,exceeds⟩,bad⟩ :=
      h (V ∩ ball a 1) (hV.inter isOpen_ball) ⟨hVa (mem_singleton a),mem_ball_self zero_lt_one⟩
    let d := fun t => dist (flow t z) a
    have dc : Continuous d := (continuous_flow.comp (continuous_id.prodMk continuous_const)).dist continuous_const
    have early (t : ℝ) (ht : t ∈ Icc (0:ℝ) n) : d t < r := @cover (t,z) ⟨hU ht,hz⟩
    let S := Ici 0 ∩ {t | r ≤ d t}
    have closed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const dc)
    have lower : BddBelow S := ⟨0,fun _ ht => ht.1⟩
    let T := sInf S
    have atT : T ∈ S := closed.csInf_mem ⟨out,hout,exceeds.le⟩ lower
    have tmin {s : ℝ} (hs : s ∈ S) : T ≤ s := csInf_le lower hs
    have long : (n:ℝ) ≤ T := by
      by_contra! hshort
      exact (early T ⟨atT.1,hshort.le⟩).not_ge atT.2
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc atT.1 dc.continuousOn
      (show r ∈ Icc (d 0) (d T) from ⟨(early 0 ⟨le_rfl,Nat.cast_nonneg _⟩).le,atT.2⟩)
    have eq := hs.2.antisymm (tmin ⟨hs.1,he.ge⟩)
    have hit : d T = r := eq ▸ he
    have before (u : ℝ) (hu : u ∈ Icc 0 T) : d u ≤ r := by
      by_contra! big
      exact big.ne' ((hu.2.antisymm (tmin ⟨hu.1,big.le⟩)) ▸ hit)
    exact ⟨z,hb,hzD,T,long,before,hit,bad T atT.1 before hit⟩
  choose z hz hDinit T ht hbefore hhit hout using one
  have Tlim := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  let A := fun t : ℝ => D ∩ (⋂ (_ : t ≤ 0), closedBall a r) ∩
    (⋂ (_ : t=0), sphere a r ∩ Wᶜ)
  have ac (t : ℝ) : IsClosed (A t) := (hD.inter (isClosed_iInter fun _ => isClosed_closedBall)).inter
    (isClosed_iInter fun _ => isClosed_sphere.inter hW.isClosed_compl)
  have good (t : ℝ) : ∀ᶠ n in atTop, flow (T n+t) (z n) ∈ A t := by
    filter_upwards [Tlim.eventually_ge_atTop (-t)] with n hn
    have hp : 0 ≤ T n+t := by linarith
    refine ⟨⟨inv _ (hDinit n) _ hp, mem_iInter.mpr fun h => hbefore n _ ⟨hp,by linarith⟩⟩,?_⟩
    apply mem_iInter.mpr
    rintro rfl
    simpa [mem_sphere] using And.intro (hhit n) (hout n)
  obtain ⟨x,rel,ha⟩ := compact_shift Tlim hK (fun n => hbox _ (hz n)) A ac good
  have zero := mem_iInter.mp (ha 0).2 rfl
  exact zero.2 (capture x rel (fun t => (ha t).1.1) (fun t ht => mem_iInter.mp (ha t).1.2 ht) zero.1)

theorem stays_or_exit_captured {m : ℕ} (k : Fin 4) {r : ℝ} (hr : 0 < r)
    (W : Set (Orthant m)) (hW : IsOpen W)
    (capture : ∀ x : ℝ → Orthant m, (∀ t, HasDerivAt (fun s => (x s).val) (field (x t).val) t) →
      (∀ t ≤ 0, dist (x t) (center m k) ≤ r) → dist (x 0) (center m k) = r → x 0 ∈ W) :
    ∃ V : Set (Orthant m), IsOpen V ∧ center m k ∈ V ∧ ∀ z ∈ V,
      (∀ t ≥ 0, dist (flow t z) (center m k) ≤ r) ∨
      ∃ T ≥ (0:ℝ), (∀ t ∈ Icc 0 T, dist (flow t z) (center m k) ≤ r) ∧
        dist (flow T z) (center m k) = r ∧ flow T z ∈ W := by
  obtain ⟨V,hV,ha,good⟩ := stays_or_exit_on (m:=m) k hr isClosed_univ (fun _ _ _ _ => trivial)
    W hW (fun x rel _ => capture x (Branch.complete_deriv rel))
  exact ⟨V,hV,ha,fun z hz => good z hz trivial⟩

end
end RelayChain.NodeCapture
#print axioms RelayChain.NodeCapture.stays_or_exit_captured
