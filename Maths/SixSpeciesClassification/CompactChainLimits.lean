import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic

/-! Actual internal chain transitivity of a compact orbit limit. This is a
topological ingredient, not an assumed resident-set or Morse decomposition. -/
namespace Maths.SixSpeciesClassification.CompactChainLimits
open Set Filter Function Topology
noncomputable section
variable {X : Type*} [MetricSpace X]

def Chain (f : X → X) (K : Set X) (ε : ℝ) (x y : X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧
    (∀ k ≤ n, p k ∈ K) ∧ (∀ k < n, dist (f (p k)) (p (k+1)) < ε)

def InternallyChainTransitive (f : X → X) (K : Set X) : Prop :=
  ∀ ε > 0, ∀ x ∈ K, ∀ y ∈ K, Chain f K ε x y

theorem omega_internal_chain_transitive [CompactSpace X] (f : X → X)
    (hf : Continuous f) (z : X) :
    InternallyChainTransitive f (omegaLimit atTop (fun n : ℕ => f^[n]) {z}) := by
  classical
  let K := omegaLimit atTop (fun n : ℕ => f^[n]) {z}
  intro ε hε x hx y hy
  obtain ⟨θ,hθ,huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by linarith)
  let δ := min θ (ε/2)
  have hδ : 0 < δ := lt_min hθ (by linarith)
  have hδθ : δ ≤ θ := min_le_left _ _
  have hδε : δ ≤ ε/2 := min_le_right _ _
  let V : Set X := ⋃ a ∈ K, Metric.ball a δ
  have hVo : IsOpen V := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))
  have hKV : K ⊆ V := by
    intro a ha
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,by simpa using hδ⟩⟩
  have hevent := eventually_mapsTo_of_isOpen_of_omegaLimit_subset
    (atTop : Filter ℕ) (fun n : ℕ => f^[n]) {z} hVo hKV
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  have visits (a : X) (ha : a ∈ K) : ∃ᶠ n : ℕ in atTop, dist ((f^[n]) z) a < δ := by
    have h := (mem_omegaLimit_iff_frequently (atTop : Filter ℕ)
      (fun n : ℕ => f^[n]) {z} a).mp ha (Metric.ball a δ) (Metric.ball_mem_nhds a hδ)
    simpa only [singleton_inter_nonempty,mem_preimage,Metric.mem_ball] using h
  obtain ⟨n,hn,hnx⟩ := frequently_atTop.mp (visits x hx) N
  obtain ⟨m,hm,hmy⟩ := frequently_atTop.mp (visits y hy) (n+1)
  have hnm : n ≤ m := by omega
  have hd : 0 < m-n := by omega
  have near (k : ℕ) : ∃ a ∈ K, dist a ((f^[n+k]) z) < δ := by
    have h := hN (n+k) (by omega) (by simp : z ∈ ({z} : Set X))
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    obtain ⟨haK,haNear⟩ := mem_iUnion.mp ha
    exact ⟨a,haK,by simpa only [Metric.mem_ball,dist_comm] using haNear⟩
  choose a haK haNear using near
  let p : ℕ → X := fun k => if k=0 then x else if k=m-n then y else a k
  have hpk (k : ℕ) (_ : k ≤ m-n) : p k ∈ K := by
    dsimp [p]
    split_ifs
    · exact hx
    · exact hy
    · exact haK k
  have hclose (k : ℕ) (_ : k ≤ m-n) : dist (p k) ((f^[n+k]) z) < δ := by
    dsimp [p]
    split_ifs with h0 hend
    · subst k
      simpa only [Nat.add_zero,dist_comm] using hnx
    · subst k
      simpa only [Nat.add_sub_of_le hnm,dist_comm] using hmy
    · exact haNear k
  refine ⟨m-n,hd,p,by simp [p],by simp [p,hd.ne'],hpk,?_⟩
  intro k hk
  have hfirst := huniform ((hclose k (by omega)).trans_le hδθ)
  have hnext := hclose (k+1) (by omega)
  have heq : f ((f^[n+k]) z) = (f^[n+(k+1)]) z := by
    rw [show n+(k+1)=(n+k)+1 by omega,iterate_succ_apply']
  rw [heq] at hfirst
  have htri := dist_triangle (f (p k)) ((f^[n+(k+1)]) z) (p (k+1))
  rw [dist_comm ((f^[n+(k+1)]) z) (p (k+1))] at htri
  linarith

/-- Internal chain transitivity passes to any limit approximated from both
directions by internally chain-transitive sets. The sets need not share a
chosen chain length, which is why the entire intermediate chain is projected. -/
theorem internal_chain_transitive_of_approximation [CompactSpace X]
    (f : X → X) (hf : Continuous f) (K : Set X)
    (approximate : ∀ δ > 0, ∃ A : Set X, InternallyChainTransitive f A ∧
      (∀ x ∈ K, ∃ a ∈ A, dist x a < δ) ∧
      (∀ a ∈ A, ∃ x ∈ K, dist x a < δ)) :
    InternallyChainTransitive f K := by
  classical
  intro ε hε x hx y hy
  obtain ⟨θ,hθ,huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/3) (by linarith)
  let δ := min θ (ε/3)
  have hδ : 0 < δ := lt_min hθ (by linarith)
  have hδθ : δ ≤ θ := min_le_left _ _
  have hδε : δ ≤ ε/3 := min_le_right _ _
  obtain ⟨A,hA,hKA,hAK⟩ := approximate δ hδ
  obtain ⟨a,ha,hxa⟩ := hKA x hx
  obtain ⟨b,hb,hyb⟩ := hKA y hy
  obtain ⟨n,hn,p,hp0,hpn,hpK,hpstep⟩ := hA (ε/3) (by linarith) a ha b hb
  have near (k : ℕ) : ∃ q ∈ K, k ≤ n → dist q (p k) < δ := by
    by_cases hk : k ≤ n
    · obtain ⟨q,hq,hnear⟩ := hAK (p k) (hpK k hk)
      exact ⟨q,hq,fun _ => hnear⟩
    · exact ⟨x,hx,fun h => False.elim (hk h)⟩
  choose q hqK hqNear using near
  let r : ℕ → X := fun k => if k=0 then x else if k=n then y else q k
  have hrK (k : ℕ) (_ : k ≤ n) : r k ∈ K := by
    dsimp [r]
    split_ifs
    · exact hx
    · exact hy
    · exact hqK k
  have hrclose (k : ℕ) (hk : k ≤ n) : dist (r k) (p k) < δ := by
    dsimp [r]
    split_ifs with h0 hend
    · subst k
      simpa only [hp0] using hxa
    · subst k
      simpa only [hpn] using hyb
    · exact hqNear k hk
  refine ⟨n,hn,r,by simp [r],by simp [r,hn.ne'],hrK,?_⟩
  intro k hk
  have hfirst := huniform ((hrclose k (by omega)).trans_le hδθ)
  have hmiddle := hpstep k hk
  have hlast := hrclose (k+1) (by omega)
  have htri1 := dist_triangle (f (r k)) (f (p k)) (r (k+1))
  have htri2 := dist_triangle (f (p k)) (p (k+1)) (r (k+1))
  rw [dist_comm (p (k+1)) (r (k+1))] at htri2
  linarith

end
end Maths.SixSpeciesClassification.CompactChainLimits
