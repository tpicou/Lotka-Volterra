import Maths.SixSpeciesClassification.Hybrid.SumClauses

/-! Both determinant incidence rules use the same seven products.
For a column rule the basis is the identity and the target is one
column of -B. For a face rule the target is r. We use the determinant
of the basis only via its strict positivity. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorIncidence
open Maths.Counterexample
open Coverage.Points (Key)
open ProfileARowCertificates (maskFace)
open AveragedFamilyClauses (Literal)
open MinorSigns (strict Five value basisColumns appendColumn interactionCode)
open MinorLinks (Link Dictionary)
open SumClauses (Factors)
noncomputable section

def erase (s : Fin 64) (i : Species) : Nat :=
  if i ∈ maskFace s.val then s.val - 2^i.val else s.val

/-- Zero-based species, one-based DIMACS atoms. -/
def atom (s : Fin 64) (i : Species) (negative : Bool) : Nat :=
  1 + 6 * erase s i + i.val + if negative then 384 else 0

def Atoms (v : Nat → Prop) (B : Interaction) (r : State) : Prop :=
  ∀ s i b, v (atom s i b) ↔
    strict (value B r (Function.update (basisColumns (maskFace s.val)) i 12)) b

inductive Mode
  | column (j : Species)
  | face (s : Fin 64)

def selected : Mode → Face
  | .column _ => ∅
  | .face s => maskFace s.val

def target : Mode → Fin 13
  | .column j => interactionCode j
  | .face _ => 12

def label (m : Mode) (i : Fin 7) : Fin 13 :=
  Fin.lastCases (target m) (basisColumns (selected m)) i

def left (B : Interaction) (r : State) (H : Five) (m : Mode) (i : Fin 7) : ℝ :=
  Fin.lastCases (-value B r (appendColumn H (target m)))
    (fun j => value B r (appendColumn H (basisColumns (selected m) j))) i

def right (B : Interaction) (r : State) (m : Mode) (i : Fin 7) : ℝ :=
  Fin.lastCases (value B r (basisColumns (selected m)))
    (fun j => value B r (Function.update (basisColumns (selected m)) j (target m))) i

theorem total (B : Interaction) (r : State) (H : Five) (m : Mode) :
    ∑ i, left B r H m i * right B r m i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [left,right,Fin.lastCases_last,Fin.lastCases_castSucc]
  rw [MinorSigns.incidence,neg_mul,add_neg_cancel]

/-- At the local factor-code level, 0 and 1 are reserved.
MinorLinks also reserves both, while atom 1 is an ordinary variable. -/
def code (id : Nat) : Nat := if id = 0 then 0 else if id = 1 then 1 else id + 2

theorem code_iff (v : Nat → Prop) (id : Nat) :
    SumClauses.read v (code id) ↔ MinorLinks.test v id := by
  by_cases zero : id = 0
  · simp [zero,code,SumClauses.read,MinorLinks.test]
  by_cases one : id = 1
  · simp [one,code,SumClauses.read,MinorLinks.test]
  simp [code,zero,one,SumClauses.read,MinorLinks.test,MinorProducts.atom]

structure Data where
  H : Five
  mode : Mode
  lhs : Fin 7 → Bool → Link
  rhs : Species → Bool → Link

def rhsCode (a : Data) (i : Species) (b : Bool) : Nat :=
  match a.mode with
  | .column _ => code (a.rhs i b).id
  | .face s => atom s i b + 2

def factors (a : Data) : Factors where
  left i b := code (a.lhs i (if i = Fin.last 6 then !b else b)).id
  right i b := Fin.lastCases (if b then 0 else 1) (fun j => rhsCode a j b) i

def pair (k : Key) (t : Dictionary) (c : MinorSigns.Columns) (p : Bool → Link) : Bool :=
  MinorLinks.check k t c false (p false) && MinorLinks.check k t c true (p true)

def checked (k : Key) (t : Dictionary) (a : Data) : Bool :=
  ((List.finRange 7).all fun i => pair k t (appendColumn a.H (label a.mode i)) (a.lhs i)) &&
  match a.mode with
  | .face _ => true
  | .column j => (List.finRange 6).all fun i =>
      pair k t (Function.update (basisColumns ∅) i (interactionCode j)) (a.rhs i)

variable {k : Key} {t : Dictionary} {B : Interaction} {r : State}
    {v : Nat → Prop} {a : Data}

theorem pair_sound (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (bound : MinorLinks.Binds t v B r) {c : MinorSigns.Columns} {p : Bool → Link}
    (ok : pair k t c p = true) (b : Bool) :
    SumClauses.read v (code (p b).id) ↔ strict (value B r c) b := by
  rw [code_iff]
  rw [pair,Bool.and_eq_true] at ok
  cases b
  · exact MinorLinks.check_sound diag fit bound _ _ _ ok.1
  · exact MinorLinks.check_sound diag fit bound _ _ _ ok.2

theorem accurate (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (bound : MinorLinks.Binds t v B r) (atoms : Atoms v B r) (ok : checked k t a = true) :
    SumClauses.Accurate (factors a) v (left B r a.H a.mode) (right B r a.mode) := by
  rw [checked,Bool.and_eq_true] at ok
  obtain ⟨columns,remaining⟩ := ok
  simp only [List.all_eq_true,List.mem_finRange,true_implies] at columns
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro b
      simpa only [factors,left,label,Fin.lastCases_last,ite_true,MinorSigns.strict_reverse]
        using pair_sound diag fit bound (columns (Fin.last 6)) (!b)
    · intro b
      simpa only [factors,left,label,Fin.lastCases_castSucc,ite_eq_right (Fin.castSucc_ne_last j)]
        using pair_sound diag fit bound (columns j.castSucc) b
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro b
      have pos := MinorSigns.principal_value B r principal (selected a.mode)
      cases b
      · exact iff_of_true trivial pos
      · exact iff_of_false id pos.not_gt
    · intro b
      simp only [factors,right,Fin.lastCases_castSucc,rhsCode]
      cases h : a.mode with
      | face s =>
        have ne : atom s j b ≠ 0 := by unfold atom; omega
        exact ⟨fun h => (atoms s j b).mp h.2,
          fun h => ⟨ne,(atoms s j b).mpr h⟩⟩
      | column k' =>
        rw [h] at remaining
        simp only [List.all_eq_true,List.mem_finRange,true_implies] at remaining
        exact pair_sound diag fit bound (remaining j) b

theorem sound (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (bound : MinorLinks.Binds t v B r) (atoms : Atoms v B r) (ok : checked k t a = true)
    {d : MinorProducts.Database} (products : MinorProducts.Binds d v)
    {i : Fin 7} {neg sx : Bool} {w : Nat} {c : List Literal}
    (matchRow : SumClauses.accepts d (factors a) i neg sx w c = true) :
    MinorProducts.Satisfied v c :=
  SumClauses.sound products (accurate diag fit principal bound atoms ok)
    (total B r a.H a.mode) matchRow

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``total, ``code_iff, ``pair_sound, ``accurate, ``sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorIncidence
