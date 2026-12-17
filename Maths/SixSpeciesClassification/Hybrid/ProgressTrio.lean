import Maths.SixSpeciesClassification.Hybrid.Progress159
import Maths.SixSpeciesClassification.Hybrid.WallTrio

/-! After the three new determinant proofs, 112 of 193 open determinant
keys and four further keys in the 557-key list are settled. The precise
key reduction and the separate grouped criterion retain all outstanding
hypotheses. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressTrio
open Points (Key PermanentKey)
open WallTrioKeys (mask1191 mask1749 mask1620)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def added : Finset Key := WallTrioKeys.keys.toFinset
def pending : Finset Key := Progress159.pending \ added

/-- The four assignments from the other list have ordered indices
502, 1619, 2069 and 2145. -/
def extraKeys : List Key :=
  [(0x3a6970820,0x184900020), (0x3659b0920,0x144900900),
   (0x3aac09820,0x288008020), (0x2e9c28320,0x248028200)]

def extraAdded : Finset Key := extraKeys.toFinset
def extraLeft : Finset Key := Progress159.extraLeft \ extraAdded
def detAdded : Finset Key := added \ extraAdded
def detPool : Finset Key :=
  (Extra.determinantRows.toFinset \ Progress414.added) \ Progress1347.added
def detLeft : Finset Key := detPool \ detAdded

theorem added_count : added.card = 116 :=
  (List.toFinset_card_of_nodup WallTrioKeys.checked.2).trans WallTrioKeys.checked.1

theorem extra_checked : extraKeys.length = 4 ∧ extraKeys.Nodup ∧
    extraKeys = [Points.representative 502, Points.representative 1619,
      Points.representative 2069, Points.representative 2145] ∧
    ∀ k ∈ extraKeys, k ∈ WallTrioKeys.keys ∧ k ∈ Extra.splitRows.drop 522 ∧
      k ∉ ExtraWeak11.keys ∧ k ∉ WallExtra16.keys := by
  decide +kernel

theorem extra_included : extraAdded ⊆ added := by
  intro k hk
  exact List.mem_toFinset.mpr (extra_checked.2.2.2 k (List.mem_toFinset.mp hk)).1

theorem extra_fresh : extraAdded ⊆ Progress159.extraLeft := by
  intro k hk
  obtain ⟨_,tail,old,earlier⟩ := extra_checked.2.2.2 k (List.mem_toFinset.mp hk)
  have inside : k ∈ Extra.splitRows.take 522 ++ Extra.splitRows.drop 522 :=
    List.mem_append.mpr (.inr tail)
  rw [List.take_append_drop] at inside
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside,fun h => old (List.mem_toFinset.mp h)⟩,
    fun h => earlier (List.mem_toFinset.mp h)⟩

/-- Check membership against the actual lists before passing to finsets.
The 112 keys need not respect the earlier choice of template for a row. -/
theorem det_checked : ∀ k ∈ WallTrioKeys.keys, k ∈ extraKeys ∨
    (k ∈ Extra.determinantRows ∧ k ∉ Wall414.keys ∧
      k ∉ Wall1347.keys ∧ k ∉ WallExtra16.keys) := by
  decide +kernel

theorem det_fresh : detAdded ⊆ detPool := by
  intro k hk
  obtain ⟨new,rest⟩ := Finset.mem_sdiff.mp hk
  have noExtra : k ∉ extraKeys := fun h => rest (List.mem_toFinset.mpr h)
  obtain ⟨inside,first,second,_⟩ :=
    (det_checked k (List.mem_toFinset.mp new)).resolve_left noExtra
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside,fun h => first (List.mem_toFinset.mp h)⟩,
    fun h => second (List.mem_toFinset.mp h)⟩

theorem added_subset : added ⊆ Progress159.pending := by
  intro k hk
  by_cases h : k ∈ extraAdded
  · have h' := extra_fresh h
    obtain ⟨prior,unused⟩ := Finset.mem_sdiff.mp h'
    exact Finset.mem_sdiff.mpr ⟨Progress159.extra_subset prior,unused⟩
  · obtain ⟨old,unused⟩ := Finset.mem_sdiff.mp (det_fresh (Finset.mem_sdiff.mpr ⟨hk,h⟩))
    have noExtra : k ∉ extraKeys := fun m => h (List.mem_toFinset.mpr m)
    have earlier :=
      ((det_checked k (List.mem_toFinset.mp hk)).resolve_left noExtra).2.2.2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Progress030.determinant_subset old,unused⟩,fun m => earlier (List.mem_toFinset.mp m)⟩

theorem extra_added_count : extraAdded.card = 4 :=
  (List.toFinset_card_of_nodup extra_checked.2.1).trans extra_checked.1

theorem det_added_count : detAdded.card = 112 := by
  unfold detAdded
  rw [Finset.card_sdiff_of_subset extra_included,added_count,extra_added_count]

theorem extra_count : extraLeft.card = 429 := by
  unfold extraLeft
  rw [Finset.card_sdiff_of_subset extra_fresh,Progress159.extra_count,extra_added_count]

theorem remaining_determinants : detLeft.card = 81 := by
  unfold detLeft
  have prior : detPool.card = 193 := Progress1347.remaining_determinants
  rw [Finset.card_sdiff_of_subset det_fresh,prior,det_added_count]

theorem pending_count : pending.card = 1041 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset added_subset,Progress159.pending_count,added_count]

private theorem remove_added (ks ts : Finset Key) (sub : ts ⊆ added) :
    (∀ k ∈ ks, PermanentKey k) ↔ ∀ k ∈ ks \ ts, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases hit : k ∈ ts
    · exact WallTrio.resolved k (List.mem_toFinset.mp (sub hit))
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,hit⟩)

theorem extra_iff :
    (∀ k ∈ Progress159.extraLeft, PermanentKey k) ↔ ∀ k ∈ extraLeft, PermanentKey k :=
  remove_added Progress159.extraLeft extraAdded extra_included

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  Progress159.required_iff_pending.trans (remove_added Progress159.pending added (by
    intro k hk
    exact hk))

def panel : List Key := WallPanel.panel.tail.tail.filter fun k =>
  decide (k ≠ mask1191 ∧ k ≠ mask1749 ∧ k ≠ mask1620)

theorem panel_count : panel.length = 13 ∧ panel.Nodup := by decide +kernel

theorem extend_panel (rest : ∀ k ∈ panel, WallOptional.Excludes k) :
    ∀ k ∈ WallPanel.panel.tail.tail, WallOptional.Excludes k := by
  intro k hk
  by_cases a : k = mask1191
  · rw [a]
    exact Wall1191.excludes
  by_cases b : k = mask1749
  · rw [b]
    exact Wall1749.excludes
  by_cases c : k = mask1620
  · rw [c]
    exact Wall1620.excludes
  have ok : decide (k ≠ mask1191 ∧ k ≠ mask1749 ∧ k ≠ mask1620) = true :=
    decide_eq_true ⟨a,b,c⟩
  exact rest k (List.mem_filter.mpr ⟨hk,ok⟩)

theorem criterion_of_pending
    (five : Assembly.Checked Progress1347.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  Progress159.criterion_of_pending five other
    (Progress159.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked Progress1347.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ panel, WallOptional.Excludes k)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress159.criterion_of_groups five other (extra_iff.mpr additional) cohort
    (extend_panel determinants) portfolio outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count, ``extra_checked, ``extra_included, ``extra_fresh,
      ``det_checked, ``det_fresh, ``added_subset, ``extra_added_count,
      ``det_added_count, ``extra_count, ``remaining_determinants, ``pending_count,
      ``extra_iff, ``required_iff_pending, ``panel_count, ``extend_panel,
      ``criterion_of_pending, ``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressTrio
