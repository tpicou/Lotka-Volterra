import Maths.LotkaVolterraRelayReduction.CertifiedConnection

/-! A compact semiflow whose negative histories in a closed neighborhood lie
on the proposed attractor traps a neighborhood and attracts it uniformly. -/
namespace Maths.LotkaVolterraRelayReduction.CompactCapture
open Set Filter Topology Function
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem uniform {F : ℝ → X → X} (cF : Continuous (uncurry F))
    (add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {C H K : Set X} (closedC : IsClosed C) (closedH : IsClosed H) (closedK : IsClosed K)
    (near : C ⊆ interior K) (invariant : ∀ s ≥ 0, MapsTo (F s) C C)
    (history : ∀ x : ℝ → X, (∀ t, ∀ s ≥ 0, x (t+s) = F s (x t)) →
      (∀ t ≤ 0, x t ∈ K) → x 0 ∈ H → x 0 ∈ C)
    (preserve : ∀ t ≥ 0, MapsTo (F t) H H) :
    ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧ ∀ O : Set X, IsOpen O → C ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ z ∈ V, z ∈ H → F t z ∈ O := by
  classical
  have segments (O : Set X) (op : IsOpen O) (cin : C ⊆ O) :
      ∃ n : ℕ, ∀ z ∈ H, ∀ b : ℝ, (n:ℝ) ≤ b →
        (∀ s ∈ Icc (0:ℝ) b, F s z ∈ K) → F b z ∈ O := by
    by_contra! bad
    choose z hz b hb stay out using bad
    let u := Ultrafilter.of (atTop : Filter ℕ)
    have sub : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have top : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_natCast_atTop_atTop
    let w := fun t n => F (b n+t) (z n)
    let x := fun t => (u.map (w t)).lim
    have lim (t : ℝ) : Tendsto (w t) (u : Filter ℕ) (𝓝 (x t)) := (u.map (w t)).le_nhds_lim
    have times (t : ℝ) : ∀ᶠ n in (u : Filter ℕ), 0 ≤ b n+t := by
      filter_upwards [(top.eventually_ge_atTop (-t)).filter_mono sub] with n hn
      linarith
    have law (t s : ℝ) (hs : 0 ≤ s) : x (t+s) = F s (x t) := by
      apply tendsto_nhds_unique (lim (t+s))
      apply (((cF.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto).comp (lim t)).congr'
      filter_upwards [times t] with n h
      simpa [w,add_assoc] using add s hs _ h (z n)
    have hk (t : ℝ) (ht : t ≤ 0) : x t ∈ K := by
      apply closedK.mem_of_tendsto (lim t)
      filter_upwards [times t] with n h using stay n _ ⟨h,by linarith⟩
    have bound (n : ℕ) : 0 ≤ b n := (Nat.cast_nonneg n).trans (hb n)
    have inside : x 0 ∈ H := closedH.mem_of_tendsto (lim 0)
      (.of_forall (fun n => by simpa [w] using preserve _ (bound n) (hz n)))
    have outside : x 0 ∈ Oᶜ := op.isClosed_compl.mem_of_tendsto (lim 0)
      (.of_forall (fun n => by simpa [w] using out n))
    exact outside (cin (history x law hk inside))
  have tube (T : ℝ) : ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧
      ∀ z ∈ V, ∀ s ∈ Icc (0:ℝ) T, F s z ∈ K := by
    obtain ⟨_,V,_,op,time,cv,prod⟩ := generalized_tube_lemma
      (isCompact_Icc (a:=(0:ℝ)) (b:=T)) closedC.isCompact (isOpen_interior.preimage cF)
      (fun ⟨s,z⟩ hz => near (invariant s hz.1.1 hz.2))
    exact ⟨V,op,cv,fun z hz s hs => interior_subset (@prod (s,z) ⟨time hs,hz⟩)⟩
  obtain ⟨U,openU,cu,step⟩ := tube 1
  obtain ⟨n,enter⟩ := segments U openU cu
  obtain ⟨V,openV,cv,start⟩ := tube n
  refine ⟨V,openV,cv,?_⟩
  have trap (z : X) (hz : z ∈ V) (hh : z ∈ H) (m : ℕ) :
      ∀ s ∈ Icc (0:ℝ) ((n:ℝ)+(m:ℝ)), F s z ∈ K := by
    induction m with
    | zero => simpa using start z hz
    | succ m ih =>
      intro s hs
      let T : ℝ := n + (m:ℝ)
      by_cases h : s ≤ T
      · exact ih s ⟨hs.1,h⟩
      · have up := enter z hh T (le_add_of_nonneg_right (Nat.cast_nonneg m)) ih
        have hst : s-T ∈ Icc (0:ℝ) 1 := by
          dsimp [T] at *
          exact ⟨by linarith,by push_cast at hs; linarith [hs.2]⟩
        have past : 0 ≤ T := by dsimp [T]; positivity
        simpa [add _ hst.1 _ past] using step _ up (s-T) hst
  intro O op cin
  obtain ⟨N,test⟩ := segments O op cin
  filter_upwards [eventually_ge_atTop (N:ℝ)] with t ht
  intro z hz hh
  apply test z hh t ht
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact fun s hs => trap z hz hh m s ⟨hs.1,by linarith [hs.2,Nat.cast_nonneg (α:=ℝ) n]⟩

end Maths.LotkaVolterraRelayReduction.CompactCapture
