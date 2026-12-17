import Maths.SixSpeciesClassification.FourGainCycles
import Maths.SixSpeciesClassification.CondensedGroupReduction

/-! A grouping for one return record. The peeling order certifies one
positive-mass anchor in every first occupation law. Together with that
anchor it enumerates the entire record, so all group tests apply also
to the possibly different second occupation law. Empty groups are allowed. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.FourGain
open Maths.Counterexample CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)

/-- The last word of the key packs four catalogue labels in cyclic order.
The diagonal and all directed crossings refer to the original realization. -/
def Provides (k : RingKey) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 6)) (B : Interaction),
    Realizes k.1.1 k.1.2 (relabel σ B) →
    PrincipalGrowth.PrincipalPositive 6 (Matrix.of (-B)) →
    Bounds (fun i => readIndex k.2.2 i.val) (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j))

structure Partition where
  assign : Nat
  anchor : Mask
  order : List (Mask × Fin 6)

namespace Partition
variable (p : Partition) (row : Fin 4 → Fin 6) (d : Record)

def group (s : Mask) : Fin 4 := Fin.ofNat 4 (p.assign >>> (2*s.val))

def vertices : List Mask := p.anchor :: p.order.map Prod.fst

def column (t : Fin 4) (k : Fin 6) : Bool :=
  k == row t ||
  p.vertices.all (fun s => p.group s != t || resident s k) ||
  (resident p.anchor k && p.vertices.all (fun s => p.group s == t || resident s k)) ||
  ((k == row (t+1) || k == row (t+2)) &&
    p.vertices.all (fun s => p.group s != t || resident s k || d.high.testBit (64*k.val+s.val)))

def valid : Bool :=
  forces d p.anchor p.order &&
  p.vertices.all (fun s => !resident s (row (p.group s))) &&
  (List.finRange 4).all (fun t => (List.finRange 6).all (p.column row d t))

structure Checked : Prop where
  mandatory : forces d p.anchor p.order = true
  empty : ∀ t s, p.group s = t → d.contains s → resident s (row t) = false
  rates : ∀ t k, k ≠ row t →
    (∀ s, p.group s = t → d.contains s → resident s k = true) ∨
    (resident p.anchor k = true ∧ ∀ s, p.group s ≠ t → d.contains s → resident s k = true) ∨
    ((∃ u, E t u ∧ row u = k) ∧ ∀ s, p.group s = t → d.contains s →
      resident s k = true ∨ d.high.testBit (64*k.val+s.val) = true)

theorem checked (h : p.valid row d = true) : p.Checked row d := by
  simp only [valid, Bool.and_eq_true_iff, List.all_eq_true, List.mem_finRange,
    Bool.not_eq_true', true_implies] at h
  have listed (s) (hs : d.contains s) : s ∈ p.vertices := by
    have eq : word p.vertices = d.scope := eq_of_beq (Bool.and_eq_true_iff.mp h.1.1).1
    rw [← bit_word, eq]
    exact hs
  refine ⟨h.1.1, ?_, ?_⟩
  · rintro _ s rfl hs
    exact h.1.2 s (listed s hs)
  intro t k ne
  have test := h.2 t k
  simp only [column, Bool.or_eq_true, Bool.and_eq_true_iff, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, ne, false_or] at test
  rcases test with (inside | ⟨atH,outside⟩) | ⟨successor,gain⟩
  · exact Or.inl fun s e hs => (inside s (listed s hs)).resolve_left (not_not.mpr e)
  · exact Or.inr (Or.inl ⟨atH,fun s e hs => (outside s (listed s hs)).resolve_left e⟩)
  · refine Or.inr (Or.inr ⟨?_,?_⟩)
    · rcases successor with one | two
      · exact ⟨t+1,Or.inl rfl,one.symm⟩
      · exact ⟨t+2,Or.inr rfl,two.symm⟩
    · intro s e hs
      rcases gain s (listed s hs) with (other | res) | hi
      · exact (other e).elim
      · exact Or.inl res
      · exact Or.inr hi

end Partition

structure Batch where
  key : RingKey
  records : List Record
  plans : List Partition

namespace Batch
variable (b : Batch)

def entry : Entry := ⟨b.key.1,b.records⟩

def row (t : Fin 4) : Fin 6 := readIndex b.key.2.2 t.val

def valid : Bool :=
  b.key.2.1 == 4 &&
  (List.finRange 4).all (fun t => (List.finRange 4).all (fun u => b.row t != b.row u || t == u)) &&
  b.records.length == b.plans.length &&
  (b.records.zip b.plans).all (fun a => a.2.valid b.row a.1)

private theorem inj_of_check (row : Fin 4 → Fin 6)
    (ok : (List.finRange 4).all (fun t =>
      (List.finRange 4).all (fun u => row t != row u || t == u)) = true) :
    Function.Injective row := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq] at ok
  exact fun t u h => (ok t u).resolve_left (not_not.mpr h)

private theorem match_record {D P : Type} (test : D → P → Bool) (ds : List D) (ps : List P)
    (len : ds.length = ps.length)
    (ok : (ds.zip ps).all (fun a => test a.1 a.2) = true)
    {d : D} (hd : d ∈ ds) : ∃ p ∈ ps, test d p = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
  have hj : i < ps.length := by rwa [← len]
  have mem : (ds[i],ps[i]) ∈ ds.zip ps :=
    List.mem_iff_getElem.mpr ⟨i,by simp [List.length_zip,hi,hj],by simp⟩
  exact ⟨ps[i],List.getElem_mem ..,List.all_eq_true.mp ok _ mem⟩

theorem checked (ok : b.valid = true) {d : Record} (hd : d ∈ b.entry.records) :
    Function.Injective b.row ∧ ∃ p, p ∈ b.plans ∧ p.Checked b.row d := by
  obtain ⟨left, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first, len⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨p,hp,good⟩ := match_record (fun d (p : Partition) => p.valid b.row d)
    b.records b.plans (eq_of_beq len) all hd
  exact ⟨inj_of_check _ (Bool.and_eq_true_iff.mp first).2, p, hp, p.checked _ _ good⟩

/-- The anchor is forced for this very record. Its resident zeros can
therefore be taken from the second mixture supplied by failure. -/
theorem excludes (ok : b.valid = true) (bounds : Provides b.key)
    {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r q : State}
    (signs : Realizes b.key.1.1 b.key.1.2 (relabel σ B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    {d : Record} (hd : d ∈ b.entry.records)
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0) : False := by
  obtain ⟨inj,p,_,hp⟩ := b.checked ok hd
  let a : Fin 4 ↪ Fin 6 := ⟨b.row,inj⟩
  let A : PrincipalGrowth.Square 6 := Matrix.of (-B)
  let u : Fin 4 → Fin 6 := σ ∘ b.row
  have hu : Function.Injective u := σ.injective.comp inj
  have inequalities : Bounds u (fun i j => A⁻¹ i j) := by
    have cert := bounds σ B signs principal
    exact ⟨cert.tri,cert.quad⟩
  exact multi_gain_excludes σ B r q d hq eq principal agree v zero a E
    (inequalities.cycles hu principal) p.group p.anchor
    (forced agree _ _ hp.mandatory v) hp.empty hp.rates

end Batch
end Maths.SixSpeciesClassification.CondensedReturns.FourGain
