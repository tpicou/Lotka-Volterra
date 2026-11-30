import Maths.SixSpeciesClassification.ProfileARootApplication

/-! Literal binding of the four published profile A root records to the
proved local consumer. A record is interpreted by actual physical growth
signs. Completeness of these records for the dynamics is not assumed proved. -/
namespace Maths.SixSpeciesClassification.ProfileARootRecords
open ProfileASupportCoverage ProfileARootCoverage ProfileARootApplication
open ProfileAActualMeans (masks)
open ProfileACanonical (present)
open ProfileARealization PositiveEquilibriumNormalization
noncomputable section

def rootScopes : Fin 4 → ℕ :=
  ![0x100a480000000000,0x1200480000000000,0x200480030000000,0xa480030000000]

def rootHigh : Fin 4 → Fin 6 → ℕ :=
  ![![0x5155040455555555,0x2232323200000000,0xd050f0f0f0f0f0f,0xd800c800300000,0xf3ff0000ffff,0xfafafafa],
    ![0x5105040455555555,0x2232323200000000,0xd050d0f0f0f0f0f,0xdb00c800330000,0xd3ff0000ffff,0xfafafafa],
    ![0x5105050555555555,0x2232323200000000,0xd050d0f0f0f0f0f,0xdb00c800330000,0xd7ff0000ffff,0xaafafafa],
    ![0x5155050555555555,0x2232323200000000,0xd050f0f0f0f0f0f,0xd800c800300000,0xf7ff0000ffff,0xaafafafa]]

def rootCells (root : Fin 4) : Finset Cell :=
  ((Finset.univ : Finset (Fin 8)).filter
    (fun k => (rootScopes root).testBit (masks k) = true)).image (fun k => support (masks k))

/-- Every set bit of the literal 64-bit root scope is one of the eight
selected canonical masks; this is a finite decoding fact. -/
theorem root_masks_complete : ∀ (root : Fin 4) (mask : Fin 64),
    (rootScopes root).testBit mask.val = true → ∃ k, masks k = mask.val := by decide

theorem root_cells_selected : ∀ root, rootCells root ⊆ selectedCells := by decide

theorem mem_root_cells : ∀ (root : Fin 4) (k : Fin 8),
    support (masks k) ∈ rootCells root ↔ (rootScopes root).testBit (masks k) = true := by decide

theorem root_escape_positive_bit : ∀ (root : Fin 4) (k : Fin 8),
    (rootScopes root).testBit (masks k) = true →
      (rootHigh root (escapeSpecies k)).testBit (masks k) = true := by decide

theorem selected_masks_small : ∀ k : Fin 8, masks k < 64 := by decide

/-- The semantic interpretation needed from a root record, stated using
actual original-coordinate growth rates at every physical resident face.
Only missing-species entries are interpreted as invasion growth. -/
def RealizesHigh (root : Fin 4) (B : Interaction) (r : State) : Prop :=
  ∀ (mask : Fin 64) (i : Fin 6), ¬ present mask.val i →
    (rootHigh root i).testBit mask.val = true →
    ∀ x : State, FacePhysical B r mask.val x → 0 < growth B r x i

/-- The consumer only needs these selected escape signs. This weaker
interface avoids importing unused propagated bits from a root record. -/
def RealizesEscapes (root : Fin 4) (B : Interaction) (r : State) : Prop :=
  ∀ k : Fin 8, (rootScopes root).testBit (masks k) = true →
    ∀ x : State, FacePhysical B r (masks k) x → 0 < growth B r x (escapeSpecies k)

theorem high_implies_escapes (root : Fin 4) (B : Interaction) (r : State)
    (hhigh : RealizesHigh root B r) : RealizesEscapes root B r := by
  intro k hk x hx
  exact hhigh ⟨masks k,selected_masks_small k⟩ (escapeSpecies k)
    (escape_species_missing k) (root_escape_positive_bit root k hk) x hx

/-- The same actual root exclusion uses only its necessary strict escapes;
unselected positive/negative sign flags are not theorem hypotheses. -/
theorem physical_root_escape_exclusion (root : Fin 4) (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hescape : RealizesEscapes root B r)
    (w : Cell → ℝ) (x : Cell → State) (hw : ∀ S, 0 ≤ w S)
    (hweight : 0 < ∑ S, w S) (hout : ∀ S, S ∉ rootCells root → w S = 0)
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hrows : ∀ i, ∑ S, w S*growth B r (x S) i ≤ 0) : False := by
  apply physical_escape_exclusion B r q hB hq heq w x hw hweight
  · intro S hS
    exact hout S (fun hm => hS (root_cells_selected root hm))
  · exact hphysical
  · intro k hk
    have hcell : support (masks k) ∈ rootCells root := by
      by_contra hn
      have hz := hout _ hn
      linarith
    exact hescape k ((mem_root_cells root k).mp hcell) _ (hphysical (masks k) hk)
  · exact hrows

/-- All four root-local finite mixtures are excluded in Lean from their
literal scope and strict sign interpretation. Neither an SMT answer nor a
hash is an input to this mathematical implication. -/
theorem physical_root_exclusion (root : Fin 4) (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hhigh : RealizesHigh root B r)
    (w : Cell → ℝ) (x : Cell → State) (hw : ∀ S, 0 ≤ w S)
    (hweight : 0 < ∑ S, w S) (hout : ∀ S, S ∉ rootCells root → w S = 0)
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hrows : ∀ i, ∑ S, w S*growth B r (x S) i ≤ 0) : False := by
  apply physical_escape_exclusion B r q hB hq heq w x hw hweight
  · intro S hS
    exact hout S (fun hm => hS (root_cells_selected root hm))
  · exact hphysical
  · intro k hk
    have hcell : support (masks k) ∈ rootCells root := by
      by_contra hn
      have hz := hout _ hn
      linarith
    have hbit := root_escape_positive_bit root k ((mem_root_cells root k).mp hcell)
    exact hhigh ⟨masks k,selected_masks_small k⟩ (escapeSpecies k)
      (escape_species_missing k) hbit _ (hphysical (masks k) hk)
  · exact hrows

#print axioms physical_root_exclusion
end
end Maths.SixSpeciesClassification.ProfileARootRecords
