import Maths.LotkaVolterraSurvivingWeights.SchurWeights

/-! Executable rational half-space intersection. Completeness is over the reals. -/
namespace Maths.LotkaVolterraRelayReduction.RationalConeSearch
abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Space (n : ℕ) := Fin n → ℝ

variable {n : ℕ}
def cast (x : Vec n) : Space n := fun i => x i
def dot (a x : Vec n) : ℚ := ∑ i, a i * x i
noncomputable def form (a : Vec n) : Space n →ₗ[ℝ] ℝ :=
  ∑ i, (a i : ℝ) • LinearMap.proj i
@[simp] theorem form_apply (a : Vec n) (x : Space n) :
    form a x = ∑ i, (a i : ℝ) * x i := by simp [form, LinearMap.sum_apply, smul_eq_mul]
theorem form_cast (a x : Vec n) : form a (cast x) = (dot a x : ℚ) := by
  simp [cast,dot]

/-- Dual description of membership sufficient for strict and weak score tests. -/
def Covers (G : List (Vec n)) (x : Space n) : Prop :=
  ∀ f : Space n →ₗ[ℝ] ℝ, (∀ g ∈ G, 0 ≤ f (cast g)) → 0 ≤ f x

def axis (i : Fin n) : Vec n := Pi.single i 1
def axes (n : ℕ) := (List.finRange n).map axis

theorem cast_axis (i j : Fin n) : cast (axis i) j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [axis,cast,h]

theorem covers_axes (x : Space n) (hn : ∀ i, 0 ≤ x i) : Covers (axes n) x := by
  intro f hf
  have decomp : x = ∑ i, x i • cast (axis i) := by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cast_axis,mul_ite]
  rw [decomp, map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul]
  exact mul_nonneg (hn i) (hf _ (List.mem_map.mpr ⟨i, List.mem_finRange i,rfl⟩))

def combine (u v : ℚ) (p q : Vec n) : Vec n := fun i => -v * p i + u * q i

def cross (a p q : Vec n) : Vec n := combine (dot a p) (dot a q) p q
theorem cross_eval (f : Space n →ₗ[ℝ] ℝ) (a p q : Vec n) :
    f (cast (cross a p q)) = -(dot a q : ℝ) * f (cast p) + (dot a p : ℝ) * f (cast q) := by
  have eq : cast (cross a p q) = (-(dot a q : ℝ)) • cast p + (dot a p : ℝ) • cast q := by
    ext i
    simp [cast,cross,combine,Pi.smul_apply,smul_eq_mul]
  rw [eq,map_add,map_smul,map_smul]; rfl

/-- Compute the row score once per generator. Keeping these numbers in the
pairs prevents nested intersections from repeatedly evaluating earlier dot products. -/
def clip (a : Vec n) (G : List (Vec n)) : List (Vec n) :=
  let labelled := G.map (fun g => (dot a g, g))
  let keep := labelled.filter (fun t => 0 ≤ t.1)
  let pos := labelled.filter (fun t => 0 < t.1)
  let neg := labelled.filter (fun t => t.1 < 0)
  keep.map Prod.snd ++ pos.flatMap (fun p => neg.map (fun q => combine p.1 q.1 p.2 q.2))

private theorem mem_clip (a g : Vec n) (G : List (Vec n)) :
    g ∈ clip a G ↔ (g ∈ G ∧ 0 ≤ dot a g) ∨
      ∃ p ∈ G, 0 < dot a p ∧ ∃ q ∈ G, dot a q < 0 ∧ cross a p q = g := by
  simp only [clip,List.mem_append,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,List.mem_map]
  constructor
  · rintro (⟨_,⟨⟨p,hp,rfl⟩,pos⟩,rfl⟩ | ⟨_,⟨⟨p,hp,rfl⟩,pos⟩,_,⟨⟨q,hq,rfl⟩,neg⟩,rfl⟩)
    · exact Or.inl ⟨hp,pos⟩
    · exact Or.inr ⟨p,hp,pos,q,hq,neg,rfl⟩
  · rintro (⟨hg,pos⟩ | ⟨p,hp,pos,q,hq,neg,rfl⟩)
    · exact Or.inl ⟨_,⟨⟨g,hg,rfl⟩,pos⟩,rfl⟩
    · exact Or.inr ⟨_,⟨⟨p,hp,rfl⟩,pos⟩,_,⟨⟨q,hq,rfl⟩,neg⟩,rfl⟩

private theorem upper_envelope {α : Type*} (L : List α) (lo : α → ℝ) (U : ℝ → Prop)
    (base : ∀ b, U b → 0 ≤ b) (bounds : ∀ x ∈ L, ∀ b, U b → lo x ≤ b) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ x ∈ L, lo x ≤ c) ∧ ∀ b, U b → c ≤ b := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp,base⟩
  | cons x L ih =>
    obtain ⟨c,hc,hl,hu⟩ := ih (fun y hy => bounds y (List.mem_cons_of_mem _ hy))
    refine ⟨max (lo x) c, hc.trans (le_max_right _ _), ?_, fun b hb =>
      max_le (bounds x (by simp) b hb) (hu b hb)⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact (hl y hy).trans (le_max_right _ _)

theorem covers_clip (a : Vec n) (G : List (Vec n)) {x : Space n}
    (old : Covers G x) (ha : 0 ≤ form a x) : Covers (clip a G) x := by
  intro f hf
  let v (g : Vec n) : ℝ := dot a g
  let s (g : Vec n) := f (cast g)
  let U (b : ℝ) := ∃ p ∈ G, 0 < dot a p ∧ b = s p / v p
  have kept (p) (hp : p ∈ G) (h : 0 ≤ dot a p) : 0 ≤ s p :=
    hf _ ((mem_clip _ _ _).2 (Or.inl ⟨hp,h⟩))
  have base (b) (hb : U b) : 0 ≤ b := by
    obtain ⟨p,hp,pos,rfl⟩ := hb
    exact div_nonneg (kept p hp pos.le) (by dsimp [v]; exact_mod_cast pos.le)
  have between (q) (hq : q ∈ G.filter (fun q => dot a q < 0)) (b) (hb : U b) :
      s q / v q ≤ b := by
    obtain ⟨p,hp,pos,rfl⟩ := hb
    obtain ⟨hq,neg⟩ := List.mem_filter.mp hq
    have hn : dot a q < 0 := of_decide_eq_true neg
    have h := hf _ ((mem_clip _ _ _).2 (Or.inr ⟨p,hp,pos,q,hq,hn,rfl⟩))
    rw [cross_eval] at h
    have hq' : v q < 0 := by dsimp [v]; exact_mod_cast hn
    have hp' : 0 < v p := by dsimp [v]; exact_mod_cast pos
    rw [div_le_iff_of_neg hq', div_mul_eq_mul_div, div_le_iff₀ hp']
    dsimp [s,v]
    nlinarith
  obtain ⟨c,hc,hl,hu⟩ := upper_envelope _ _ U base between
  have bound (g) (hg : g ∈ G) : c * v g ≤ s g := by
    rcases lt_trichotomy (dot a g) 0 with neg | zero | pos
    · have h := hl g (List.mem_filter.mpr ⟨hg,decide_eq_true neg⟩)
      exact (div_le_iff_of_neg (by dsimp [v]; exact_mod_cast neg : v g < 0)).mp h
    · have z : v g = 0 := by dsimp [v]; exact_mod_cast zero
      simpa [z] using kept g hg zero.ge
    · exact (le_div_iff₀ (by dsimp [v]; exact_mod_cast pos : 0 < v g)).mp (hu _ ⟨g,hg,pos,rfl⟩)
  have residual := old (f - c • form a) (by
    intro g hg
    change 0 ≤ s g - c * form a (cast g)
    rw [form_cast]
    exact sub_nonneg.mpr (bound g hg))
  change 0 ≤ f x - c * form a x at residual
  linarith [mul_nonneg hc ha]

theorem clip_valid (a : Vec n) (G : List (Vec n)) (f : Space n →ₗ[ℝ] ℝ)
    (h : ∀ g ∈ G, 0 ≤ f (cast g)) : ∀ g ∈ clip a G, 0 ≤ f (cast g) := by
  intro g hg
  rcases (mem_clip _ _ _).1 hg with ⟨hg,_⟩ | ⟨p,hp,pos,q,hq,neg,rfl⟩
  · exact h _ hg
  · rw [cross_eval]
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr (by exact_mod_cast neg.le)) (h _ hp))
      (mul_nonneg (by exact_mod_cast pos.le) (h _ hq))

theorem clip_current (a : Vec n) (G : List (Vec n)) :
    ∀ g ∈ clip a G, 0 ≤ form a (cast g) := by
  intro g hg
  rcases (mem_clip _ _ _).1 hg with ⟨_,h⟩ | ⟨p,_,_,q,_,_,rfl⟩
  · rw [form_cast]; exact_mod_cast h
  · rw [cross_eval,form_cast,form_cast]; nlinarith

def rays (n : ℕ) (rows : List (Vec n)) := rows.foldr clip (axes n)

theorem rays_cover (rows : List (Vec n)) (x : Space n) (hn : ∀ i, 0 ≤ x i)
    (h : ∀ a ∈ rows, 0 ≤ form a x) : Covers (rays n rows) x := by
  induction rows with
  | nil => exact covers_axes x hn
  | cons a rows ih => exact covers_clip a _ (ih (fun b hb => h b (by simp [hb]))) (h a (by simp))

theorem rays_valid (rows : List (Vec n)) : ∀ g ∈ rays n rows,
    (∀ i, 0 ≤ cast g i) ∧ ∀ a ∈ rows, 0 ≤ form a (cast g) := by
  induction rows with
  | nil =>
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨fun j => by simp [axis,cast,Pi.single_apply]; split <;> norm_num, by simp⟩
  | cons a rows ih =>
    intro g hg
    refine ⟨fun i => clip_valid a _ (LinearMap.proj i) (fun q hq => (ih q hq).1 i) g hg, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact clip_current _ _ _ hg
    · exact clip_valid a _ (form b) (fun q hq => (ih q hq).2 b hb) g hg

end Maths.LotkaVolterraRelayReduction.RationalConeSearch
