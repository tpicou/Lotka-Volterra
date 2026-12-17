import Maths.SixSpeciesClassification.TwoLossProfile
import Maths.SixSpeciesClassification.GroupedDual
import Maths.SixSpeciesClassification.CondensedGroupForcing
import Maths.SixSpeciesClassification.CondensedGroupReduction

/-! A single plan format for the four ordinary groups and the joint group.
The order forces a first-law anchor. All group tests use the full record,
since some masses may vanish or become positive under the second law. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)

structure Partition where
  assign : Nat
  anchor : Mask
  order : List (Mask × Fin 6)

namespace Partition
variable (p : Partition) (row : Fin 4 → Fin 6) (d : Record)

def group (s : Mask) : Fin 5 := Fin.ofNat 5 ((p.assign >>> (3*s.val)) % 8)

def vertices : List Mask := p.anchor :: p.order.map Prod.fst

def column (g : Fin 5) (k : Fin 6) : Bool :=
  (resident p.anchor k && p.vertices.all (fun s => p.group s == g || resident s k)) ||
  decide (∃ t, Loss g t ∧ row t = k) ||
  p.vertices.all (fun s => p.group s != g || resident s k ||
    (decide (∃ t, Gain g t ∧ row t = k) && d.high.testBit (64*k.val+s.val)))

def valid : Bool :=
  forces d p.anchor p.order &&
  p.vertices.all (fun s => (List.finRange 4).all (fun t =>
    decide (¬ Loss (p.group s) t) || !resident s (row t))) &&
  (List.finRange 5).all (fun g => (List.finRange 6).all (p.column row d g))

structure Checked : Prop where
  mandatory : forces d p.anchor p.order = true
  absent : ∀ s t, d.contains s → Loss (p.group s) t → resident s (row t) = false
  rates : ∀ g k,
    (resident p.anchor k = true ∧ ∀ s, p.group s ≠ g → d.contains s → resident s k = true) ∨
    (∃ t, Loss g t ∧ row t = k) ∨
    ∀ s, p.group s = g → d.contains s → resident s k = true ∨
      ((∃ t, Gain g t ∧ row t = k) ∧ d.high.testBit (64*k.val+s.val) = true)

theorem checked (ok : p.valid row d = true) : p.Checked row d := by
  simp only [valid, Bool.and_eq_true_iff, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  have listed (s) (hs : d.contains s) : s ∈ p.vertices := by
    have eq : word p.vertices = d.scope := eq_of_beq (Bool.and_eq_true_iff.mp ok.1.1).1
    rw [← bit_word, eq]
    exact hs
  refine ⟨ok.1.1,?_,?_⟩
  · exact fun s t hs h => (ok.1.2 s (listed s hs) t).resolve_left (not_not.mpr h)
  intro g k
  have test := ok.2 g k
  simp only [column, Bool.or_eq_true, Bool.and_eq_true_iff, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq] at test
  rcases test with (⟨hit,outside⟩ | loss) | pointwise
  · exact Or.inl ⟨hit,fun s e hs => (outside s (listed s hs)).resolve_left e⟩
  · exact Or.inr (Or.inl loss)
  · right
    right
    intro s e hs
    rcases pointwise s (listed s hs) with (other | res) | hi
    · exact (other e).elim
    · exact Or.inl res
    · exact Or.inr hi

/-- A matching coefficient handles a loss of either sign. For a gain we
use the upper comparison only at a nonresident strict invader. Auxiliary
zeros have to be justified by the same anchor in the first law. -/
theorem excludes {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r q : State}
    (ok : p.Checked row d) (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0)
    (weights : ∃ a u, Multipliers row (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) a u) :
    False := by
  obtain ⟨a,u,m⟩ := weights
  obtain ⟨w,aux⟩ := zero p.anchor (forced agree _ _ ok.mandatory v)
  let face (s : Mask) := cell ((encode σ).symm s)
  let x (s : Mask) (i : Fin 6) := formalFace B r (face s) (σ i)
  let f (s : Mask) (i : Fin 6) := formalRate B r (face s) (σ i)
  refine grouped_dual_excludes (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) (q ∘ σ)
    (fun _ => hq _) w.w w.nonneg (by rw [w.mass]; exact zero_lt_one) x f
    (fun s _ => equilibrium_balance σ B r q (formalFace B r (face s)) principal eq)
    p.group a (fun i => (m.positive i).le) u m.nonneg m.nonzero ?_ ?_ w.saturated
  · intro s i hs hi
    obtain ⟨t,loss,rfl⟩ := m.support (p.group s) i hi
    have absent := ok.absent s t (w.inside _ hs) loss
    exact formalFace_absent _ _ _ _ (fun b =>
      Bool.false_ne_true (absent.symm.trans ((mem_display σ s _).mp b)))
  · intro g k
    rcases ok.rates g k with ⟨atH,outside⟩ | ⟨t,loss,rfl⟩ | inside
    · exact Or.inr ⟨aux k atH,fun s h hs => w.resident_zero s hs _ (outside s h (w.inside _ hs))⟩
    · left
      intro s _ _
      rw [m.source g t loss]
    · left
      intro s h hs
      by_cases res : resident s k = true
      · have hz : f s k = 0 := w.resident_zero s hs k res
        rw [hz,mul_zero,mul_zero]
      obtain ⟨⟨t,gain,rfl⟩,bit⟩ := (inside s h (w.inside _ hs)).resolve_left res
      exact mul_le_mul_of_nonneg_right (m.target g t gain)
        ((agree s _ (Bool.eq_false_iff.mpr res)).1 bit).le

end Partition

structure Batch where
  key : Nat × Nat
  rowCode : Nat
  items : List (Record × Partition)

namespace Batch
variable (b : Batch)

def row (t : Fin 4) : Fin 6 := readIndex b.rowCode t.val

def entry : Entry := ⟨b.key,b.items.map Prod.fst⟩

def valid : Bool := b.items.all (fun a => a.2.valid b.row a.1)

theorem checked (ok : b.valid = true) {d : Record} (hd : d ∈ b.entry.records) :
    ∃ p : Partition, p.Checked b.row d := by
  obtain ⟨pair,mem,eq⟩ := List.mem_map.mp hd
  rw [← eq]
  exact ⟨pair.2,pair.2.checked b.row pair.1 (List.all_eq_true.mp ok _ mem)⟩

end Batch
end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
