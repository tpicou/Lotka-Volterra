import Maths.SixSpeciesClassification.Hosts.C1Quotient

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification MotifHosts RelayHosts Filter Topology
open Clone.M4 (projection)
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

private theorem growth_core (H : Interaction) (s : ℝ) (z : State) (i : Fin 5) :
    perCapita (productA H s) (productR H s) z i.castSucc =
      Clone.growth (core H s) (fun j : Fin 5 => productR H s j.castSucc)
        (fun j : Fin 5 => z j.castSucc) i := by
  rw [perCapita,Fin.sum_univ_castSucc]
  simp [Clone.growth,core_entries,show Fin.last 5 = (5 : Fin 6) from rfl,(product_edges H s).1 i]

private abbrev Bounds (B : Interaction) (r : State) :=
  ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ∀ x, (∀ i, 0 < x 0 i) → Solution B r x →
    ∀ᶠ t : ℝ in atTop, ∀ i, lo ≤ x t i ∧ x t i ≤ hi

/-- The independent last species converges to one. The other five coordinates
lift to a solution of the host. -/
private theorem transfer_bounds (H : Interaction) (s : ℝ) (agree : compatible H)
    (bounds : Bounds (PerturbedBox.matrix A (syncDirection H) s)
      (fun i => productR H s (projection i).castSucc)) :
    Bounds (productA H s) (productR H s) := by
  obtain ⟨lo,hi,hlo,hlt,box⟩ := bounds
  refine ⟨min lo (1/2),max hi 2,lt_min hlo (by norm_num),
    (min_le_left _ _).trans_lt (hlt.trans_le (le_max_left _ _)),?_⟩
  intro x x0 sol
  let y := fun t (j : Fin 5) => x t j.castSucc
  let rr := fun j : Fin 5 => productR H s j.castSucc
  have coreSol : Clone.Solution (core H s) rr y := by
    intro t ht i
    change HasDerivAt _ (x t i.castSucc * _) t
    rw [← growth_core H s (x t) i]
    exact sol t ht i.castSucc
  have liftSol := Clone.solution_lift projection (fun _ => 1) (rr ∘ projection) rr
    (PerturbedBox.matrix A (syncDirection H) s) (core H s) (fun _ => rfl) (sync_block H agree s) coreSol
  have b := box _ (fun i => by simpa [Clone.lift,y] using x0 (projection i).castSucc) liftSol
  have e := product_edges H s
  have pos := DissipativeBounds.solution_positive _ _ x sol x0
  have limit : Tendsto (fun t => x t 5) atTop (𝓝 1) := by
    apply RelayChain.logistic_tendsto (a := fun _ => 1) zero_lt_one (fun t ht => pos t ht 5) tendsto_const_nhds
    intro t ht
    have growth : perCapita (productA H s) (productR H s) (x t) 5 = 1 - x t 5 := by
      rw [perCapita,Fin.sum_univ_castSucc]
      simp [e.2.2,fun j => (e.1 j).1,show Fin.last 5 = (5 : Fin 6) from rfl,e.2.1,sub_eq_add_neg]
    change HasDerivAt _ (x t 5 * (1 - x t 5)) t
    rw [← growth]
    exact sol t ht 5
  filter_upwards [b,limit.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)),
    limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with t bt low high i
  refine Fin.lastCases ⟨(min_le_right _ _).trans low.le,high.le.trans (le_max_right _ _)⟩ (fun j => ?_) i
  obtain ⟨a,ha⟩ := Clone.M4.realization.1 j
  have coreB : lo ≤ x t j.castSucc ∧ x t j.castSucc ≤ hi := by simpa [Clone.lift,y,ha] using bt a
  exact ⟨(min_le_left _ _).trans coreB.1,coreB.2.trans (le_max_left _ _)⟩

theorem compatible_failure (H : Interaction) (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (agree : compatible H)
    (keep : ∀ i j, (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  have diag : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, core H s i i < 0 := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun s => core H s i i) := by unfold core; fun_prop
    have h : core H 0 i i < 0 := by
      simp only [core,zero_mul,add_zero,coreMatrix,Packet.A]
      exact_mod_cast (show ∀ a : Fin 5, parent.interaction a.castSucc a.castSucc < 0 by decide +kernel) i
    exact c.continuousAt.eventually (gt_mem_nhds h)
  obtain ⟨s,hs,bad,hd⟩ := ((sync_signs H keep).and
    ((SupportCharts.perturbed_failure (parent.witness MotifRow4.checked) (parent.face 63)
      (padded (quotientDirection H))).and (diag.filter_mono nhdsWithin_le_nhds))).exists
  let rr := fun j : Fin 5 => productR H s j.castSucc
  let q := parent.face 63
  have eq (i : Fin 5) : 0 < q i.castSucc ∧ Clone.growth (core H s) rr (fun j : Fin 5 => q j.castSucc) i = 0 := by
    obtain ⟨pos,hq⟩ := positive_equilibrium parent MotifRow4.checked
    refine ⟨pos _,?_⟩
    rw [← growth_core H s q i]
    change PerturbedBox.rate parent.A _ parent.r q s q i.castSucc = 0
    simp [PerturbedBox.rate_eq,hq,q]
  have liftEq := Clone.equilibrium_lift projection (fun _ => 1) (rr ∘ projection) rr
    (fun j : Fin 5 => q j.castSucc) (PerturbedBox.matrix A (syncDirection H) s) (core H s)
    (fun _ => zero_lt_one) (fun _ => rfl) (sync_block H agree s) eq
  intro hp
  have full := hp _ hs (rr ∘ projection) ⟨_,fun i => (liftEq i).1,fun i => (liftEq i).2⟩
  exact bad ⟨product_exists H s agree hs hn ha hd,transfer_bounds H s agree full.2⟩

/-- The location of the named C1 copy fixes the two recipient rows to compare. -/
def ordering {H : Interaction} {hn : ∀ i, H i i < 0}
    (loc : c1.graph.V ↪ (graph H hn).V) : Equiv.Perm (Fin 6) :=
  let e := (finCongr c1_catalogue.2.2.1.symm).toEmbedding.trans loc
  Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩

private theorem copy_signs {H : Interaction} (hn : ∀ i, H i i < 0)
    (loc : c1.graph.V ↪ (graph H hn).V)
    (pres : ∀ i j, i ≠ j → (0 < c1.graph.matrix i j → 0 < H (loc i) (loc j)) ∧
      (c1.graph.matrix i j < 0 → H (loc i) (loc j) < 0)) :
    ∀ i j, (A i j < 0 → relabel (ordering (hn:=hn) loc) H i j < 0) ∧
      (0 < A i j → 0 < relabel (ordering (hn:=hn) loc) H i j) := by
  intro i j
  have entry := numeric_data.1 i j
  by_cases eq : i = j
  · subst j
    have d : A i i < 0 := by
      unfold A
      exact_mod_cast (show ∀ a, baseQ a a < 0 by decide +kernel) i
    exact ⟨fun _ => hn _, fun h => (d.not_gt h).elim⟩
  let e := finCongr c1_catalogue.2.2.1.symm
  have p := pres (e i) (e j) (e.injective.ne eq)
  erw [matrix_eq_code c1 (e i) (e j)] at p
  constructor
  · intro h
    apply p.2
    unfold A at h
    exact_mod_cast entry.1.mp (by exact_mod_cast h : baseQ i j < 0)
  · intro h
    apply p.1
    unfold A at h
    exact_mod_cast entry.2.mp (by exact_mod_cast h : 0 < baseQ i j)

theorem compatible_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn))
    (copy : ∃ loc : c1.graph.V ↪ (graph H hn).V,
      (∀ i j, i ≠ j → (0 < c1.graph.matrix i j → 0 < H (loc i) (loc j)) ∧
        (c1.graph.matrix i j < 0 → H (loc i) (loc j) < 0)) ∧
      compatible (relabel (ordering (hn:=hn) loc) H)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨loc,pres,agree⟩ := copy
  let σ := ordering (hn:=hn) loc
  let J := relabel σ H
  have neg (i) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) := ⟨σ.toEmbedding, fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub ha
  intro hp
  apply compatible_failure J neg adm agree (copy_signs hn loc pres)
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common hp)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  intro B signs r eq
  exact ⟨eco.2 B signs r eq,(permanent_iff_eventual_box B r).mp (hj B signs r eq)⟩

/-- All signed extensions, including incompatible ones, have realizations with
a positive equilibrium and precisely the original invasion rates at both nodes. -/
theorem matched_host_realizations {H : Interaction} (hn : ∀ i, H i i < 0)
    (copy : Embeds c1.graph (graph H hn)) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ᶠ s in 𝓝[>] (0:ℝ),
      let J := relabel σ H
      Maths.LotkaVolterra.SameSigns (matrix J s) J ∧
      (∃ z, (∀ i, 0 < z i) ∧ ∀ i, perCapita (matrix J s) (rates J s) z i = 0) ∧
      ∀ i, perCapita (matrix J s) (rates J s) (point 54) i = perCapita A r (point 54) i ∧
        perCapita (matrix J s) (rates J s) (point 53) i = perCapita A r (point 53) i := by
  obtain ⟨loc,pres⟩ := copy
  let σ := ordering (hn:=hn) loc
  let J := relabel σ H
  refine ⟨σ,?_⟩
  filter_upwards [host_signs J (copy_signs hn loc pres),
    (interior_equilibrium J).filter_mono nhdsWithin_le_nhds] with s signs eq
  exact ⟨signs,eq,matched_rates J s⟩

#print axioms compatible_host_failure
#print axioms matched_host_realizations
end
end C1Hosts
