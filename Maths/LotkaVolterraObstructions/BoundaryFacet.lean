import Maths.LotkaVolterraObstructions.Semiflow

/-! Stability and attraction along the faces of the relay semiflow.
Adapted from Maths/Counterexample/BoundaryChain.lean at 7260b21. -/

namespace RelayChain.BoundaryFacet
open Family Set Filter Topology
variable {m : ℕ}

def ChainGood (G O : Set (Orthant m)) (z : Orthant m) : Prop :=
  (∀ t, 0 ≤ t → flow t z ∈ O) ∧
    ∀ V : Set (Orthant m), IsOpen V → G ⊆ V → ∀ᶠ t : ℝ in atTop, flow t z ∈ V

def faceBasin (i : Species m) (G O : Set (Orthant m)) : Set (Orthant m) :=
  _root_.interior {z : Orthant m | z.val i = 0 → ChainGood G O z}

theorem stays_in_facet {z : Orthant m} {i : Species m} (hz : z.val i = 0) {T : ℝ}
    (hT : 0 ≤ T) : (flow T z).val i = 0 := by
  exact (flow_support z T hT i).1.mpr hz

private theorem good_of_later {G O : Set (Orthant m)} {z : Orthant m} {T : ℝ} (hT : 0 ≤ T)
    (hpre : ∀ t ∈ Icc 0 T, flow t z ∈ O)
    (hlater : ChainGood G O (flow T z)) : ChainGood G O z := by
  constructor
  · intro t ht
    by_cases h : t ≤ T
    · exact hpre t ⟨ht,h⟩
    · have ht' := sub_nonneg.mpr (le_of_not_ge h)
      simpa [← flow_add hT ht'] using hlater.1 (t-T) ht'
  · intro V hV hGV
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hlater.2 V hV hGV)
    apply eventually_atTop.mpr
    refine ⟨T + max 0 a, ?_⟩
    intro t ht
    have ht' : 0 ≤ t-T := by linarith [le_max_left (0:ℝ) a]
    have he : a ≤ t-T := by linarith [le_max_right (0:ℝ) a]
    simpa [← flow_add hT ht'] using ha (t-T) he

/-- An orbit segment in an open target, ending inside the downstream open
basin, puts its initial point inside that same open basin on the facet. -/
theorem faceBasin_of_later (i : Species m) {G O : Set (Orthant m)} (hO : IsOpen O)
    {z : Orthant m} {T : ℝ} (hT : 0 ≤ T) (hpath : ∀ s ∈ Icc 0 T, flow s z ∈ O)
    (hend : flow T z ∈ faceBasin i G O) : z ∈ faceBasin i G O := by
  obtain ⟨D, U, _, hU, hD, hzu, hsub⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := T)) (isCompact_singleton (x := z))
    (hO.preimage continuous_flow)
    (by
      rintro ⟨s,y⟩ ⟨hs, hy⟩
      have heq : y = z := mem_singleton_iff.mp hy
      exact heq ▸ hpath s hs)
  have hf : Continuous (flow (m := m) T) :=
    continuous_flow.comp (continuous_const.prodMk continuous_id)
  let V := U ∩ flow T ⁻¹' faceBasin i G O
  apply mem_interior.mpr
  refine ⟨V, ?_, hU.inter (isOpen_interior.preimage hf), hzu (mem_singleton z), hend⟩
  intro y hy hzero
  apply good_of_later hT (fun s hs => hsub (a := (s, y)) ⟨hD hs, hy.1⟩)
  exact (interior_subset hy.2) (stays_in_facet hzero hT)

/-- An edge whose endpoint already has a trapping and attraction neighborhood
inherits such a neighborhood at every finite point along the edge. -/
theorem edge_mem_faceBasin (i : Species m) {G O : Set (Orthant m)} (hO : IsOpen O)
    {e : ℝ → Orthant m} {p : Orthant m} (hG : ∀ s, e s ∈ O)
    (he : ∀ s t, 0 ≤ t → flow t (e s) = e (t+s))
    (ht : Tendsto e atTop (𝓝 p)) (hp : p ∈ faceBasin i G O) (a : ℝ) :
    e a ∈ faceBasin i G O := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (ht.eventually (isOpen_interior.mem_nhds hp))
  let T := max 0 (b-a)
  have hT : 0 ≤ T := le_max_left ..
  apply faceBasin_of_later i hO hT
  · intro s hs
    rw [he _ _ hs.1]
    exact hG _
  · rw [he _ _ hT]
    exact hb _ (by dsimp [T]; linarith [le_max_right 0 (b-a)])

/-- A terminal node on its invader-deleted facet supplies the initial open
basin for the backwards induction through the edges. -/
theorem terminal_mem_faceBasin (i : Species m) {p : Orthant m} {G O : Set (Orthant m)}
    (hO : IsOpen O) (hGO : G ⊆ O) (hp : p ∈ G)
    (stable : ∀ ε > (0:ℝ), ∃ V : Set (Orthant m), IsOpen V ∧ p ∈ V ∧
      ∀ z ∈ V, z.val i = 0 → ∀ t ≥ 0, dist (flow t z) p < ε)
    (attracts : ∃ V : Set (Orthant m), IsOpen V ∧ p ∈ V ∧
      ∀ z ∈ V, z.val i = 0 → Tendsto (fun t => flow t z) atTop (𝓝 p)) :
    p ∈ faceBasin i G O := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO _ (hGO hp)
  obtain ⟨V, hV, hpV, hstay⟩ := stable ε hε
  obtain ⟨W, hW, hpW, hattr⟩ := attracts
  apply mem_interior.mpr
  refine ⟨V ∩ W, ?_, hV.inter hW, hpV, hpW⟩
  intro z hz hzero
  exact ⟨fun t ht => hball (hstay z hz.1 hzero t ht),
    fun D hD hGD => (hattr z hz.2 hzero).eventually (hD.mem_nhds (hGD hp))⟩

/-- A node outside a closed coordinate facet needs no trapping estimate on
that facet. -/
theorem outside_mem_faceBasin (i : Species m) (G O : Set (Orthant m)) {z : Orthant m}
    (h : z.val i ≠ 0) : z ∈ faceBasin i G O := by
  apply mem_interior.mpr
  exact ⟨{y : Orthant m | y.val i ≠ 0}, fun _ hz hzero => (hz hzero).elim,
    isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const, h⟩

/-- Either capture in a downstream basin, or staying forever in a small
ball and converging to its center, supplies an upstream basin. -/
theorem captured_node_mem_faceBasin (i : Species m) {G O : Set (Orthant m)} {p : Orthant m}
    (hp : p ∈ G) {V : Set (Orthant m)} (hV : IsOpen V) (hpV : p ∈ V)
    (h : ∀ z ∈ V, z.val i = 0 →
      ((∀ s, 0 ≤ s → flow s z ∈ O) ∧ Tendsto (fun t => flow t z) atTop (𝓝 p)) ∨
        ∃ T : ℝ, 0 ≤ T ∧ (∀ s ∈ Icc 0 T, flow s z ∈ O) ∧
          flow T z ∈ faceBasin i G O) : p ∈ faceBasin i G O := by
  apply mem_interior.mpr
  refine ⟨V, ?_, hV, hpV⟩
  intro z hz hzero
  rcases h z hz hzero with ⟨hstay, hlim⟩ | ⟨T,hT,hpath,hend⟩
  · exact ⟨hstay, fun D hD hGD => hlim.eventually (hD.mem_nhds (hGD hp))⟩
  · exact good_of_later hT hpath ((interior_subset hend) (stays_in_facet hzero hT))

private theorem uniform_facet_hits {i : Species m} {G O K : Set (Orthant m)} (hK : IsCompact K)
    (hpt : K ⊆ faceBasin i G univ) (hbas : G ⊆ faceBasin i G O) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ K, z.val i = 0 → flow t z ∈ O := by
  let F : Set (Orthant m) := {z | z.val i = 0}
  have hF : IsClosed F := isClosed_eq ((continuous_apply i).comp continuous_subtype_val)
    continuous_const
  let W (n : ℕ) : Set (Orthant m) := ⋃ s ∈ Icc (0 : ℝ) n, flow s ⁻¹' faceBasin i G O
  have ho (n : ℕ) : IsOpen (W n) := isOpen_biUnion fun s _ => isOpen_interior.preimage
    (continuous_flow.comp (continuous_const.prodMk continuous_id))
  have hcov : K ∩ F ⊆ ⋃ n, W n := by
    intro z hz
    have hgood : ChainGood G univ z := (interior_subset (hpt hz.1)) hz.2
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hgood.2 _ isOpen_interior hbas)
    let s := max 0 b
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨s, ⟨le_max_left ..,hn⟩, hb s (le_max_right ..)⟩⟩
  have hm : Monotone W := by
    intro a b hab z hz
    obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨s, ⟨hs.1,hs.2.trans (by exact_mod_cast hab)⟩,hz⟩
  obtain ⟨N, hN⟩ := (hK.inter_right hF).elim_directed_cover W ho hcov hm.directed_le
  filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
  intro z hz hzero
  obtain ⟨s,hs,hz'⟩ := mem_iUnion₂.mp (hN (show z ∈ K ∩ F from ⟨hz,hzero⟩))
  have hst : 0 ≤ t-s := sub_nonneg.mpr (hs.2.trans ht)
  have hg : ChainGood G O (flow s z) :=
    (interior_subset hz') (stays_in_facet hzero hs.1)
  simpa [← flow_add hs.1 hst] using hg.1 (t-s) hst

/-- Stability on each closed facet and pointwise attraction on an open basin
give uniform attraction of one neighborhood on the full boundary. Compactness
gives finite entry-time bounds, also for initial values shared by several facets. -/
theorem relative_boundary_of_faceBasins {G : Set (Orthant m)} (hG : IsCompact G)
    (h : ∀ O : Set (Orthant m), IsOpen O → G ⊆ O → ∀ i : Species m, G ⊆ faceBasin i G O) :
    ∃ B : Set (Orthant m), IsOpen B ∧ G ⊆ B ∧ ∀ O : Set (Orthant m), IsOpen O → G ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, (∃ i, z.val i = 0) → flow t z ∈ O := by
  let : LocallyCompactSpace (Orthant m) :=
    (isClosed_Ici (a := (0 : State m))).locallyCompactSpace
  let U := ⋂ i, faceBasin i G univ
  have hU : IsOpen U := isOpen_iInter_of_finite (fun _ => isOpen_interior)
  have hGU : G ⊆ U := subset_iInter (h univ isOpen_univ (subset_univ _))
  obtain ⟨K, hK, hGK, hKU⟩ := exists_compact_between hG hU hGU
  refine ⟨_root_.interior K, isOpen_interior, hGK, ?_⟩
  intro O hO hGO
  have htime (i : Species m) := uniform_facet_hits (i := i) hK
    (fun x hx => mem_iInter.mp (hKU hx) i) (h O hO hGO i)
  filter_upwards [Filter.eventually_all.mpr htime] with t ht
  rintro z hz ⟨i,hzero⟩
  exact ht i z (interior_subset hz) hzero

end RelayChain.BoundaryFacet
