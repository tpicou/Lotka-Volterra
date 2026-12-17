import Maths.SixSpeciesClassification.MomentFamily

/-! Short directed proofs of inconsistency in the sign domains.
Each row instruction checks every term except one. A compensating sign
is forced at the remaining term if one checked sign was strict. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
open Maths.Counterexample
open ProfileAUVWMixtures (resident)

abbrev Known := List (Lit × Bool)

def knows (f : Family) (K : Known) (l : Lit) (s : Bool) : Bool :=
  initial f l s || K.any fun h => decide (h.1 = l) && (!s || h.2)

/-- Row number modulo 16 selects the equation or the observable. Rows
0–63 use one centered face, rows 64–69 one resident tilt, and larger
rows the defining relation for a tilt. -/
def terms (b : LawBatch) (f : Family) (code : Nat) : List Lit :=
  let n := code / 16
  let k := code % 16
  if n < 70 then
    let o := if n < 64 then Sum.inl (Fin.ofNat 64 n) else Sum.inr (Fin.ofNat 6 (n-64))
    signedRow (lawAt b k) o
  else
    tilt f (Fin.ofNat 6 (n-70)) (if k < 6 then Sum.inl (Fin.ofNat 6 k) else Sum.inr (Fin.ofNat 6 (k-6)))

def line (b : LawBatch) (f : Family) (code : Nat) : List Lit :=
  let L := terms b f (code / 32)
  if code.testBit 4 then L.map reverse else L

/-- A pivot in the low nibble indexes the signed terms in the chosen
orientation. Pivot 15 requests an immediate contradiction. -/
def run (b : LawBatch) (f : Family) (K : Known) : List Nat → Bool
  | [] => false
  | c :: cs =>
    let L := line b f c
    let strict := L.any fun t => knows f K t true
    if c % 16 == 15 then strict && L.all (fun t => knows f K t false)
    else
      match L[c%16]? with
      | none => false
      | some p =>
        L.all (fun t => decide (t = p) || knows f K t false) &&
          run b f ((reverse p,strict) :: K) cs

def refutes (b : LawBatch) (f : Family) (proof : List Nat) : Bool :=
  f.covers && run b f [] proof

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (w : WeightedFaces σ B r)
    {f : Family} {b : LawBatch} {K : Known}

def Valid (K : Known) : Prop := ∀ h ∈ K, TrueSign w h.1 h.2

private theorem read_known (fit : Fits w f) (covers : f.covers = true) (ok : Valid w K)
    (l : Lit) (s : Bool) (h : knows f K l s = true) : TrueSign w l s := by
  rcases Bool.or_eq_true_iff.mp h with base | mem
  · exact initial_sound w fit covers _ _ base
  obtain ⟨⟨m,t⟩,hm,found⟩ := List.any_eq_true.mp mem
  have checked := ok _ hm
  change TrueSign w m t at checked
  change (decide (m = l) && (!s || t)) = true at found
  obtain ⟨same,st⟩ := Bool.and_eq_true_iff.mp found
  obtain rfl := of_decide_eq_true same
  cases s <;> cases t <;> first | exact checked | exact le_of_lt checked | contradiction

private theorem line_balanced (fit : Fits w f) (hb : b ∈ batches)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B)) (c : Nat) :
    Balanced w (line b f c) := by
  have all (n : Nat) : Balanced w (terms b f n) := by
    unfold terms
    dsimp only
    split
    · exact lawAt_balanced w hb signed _ _
    · exact tilt_balanced w fit _ _
  unfold line
  dsimp only
  split
  · exact Balanced.negate w (all _)
  · exact all _

private theorem pivot_sound {L : List Lit} (bal : Balanced w L) (p : Lit) (hp : p ∈ L)
    (others : ∀ t ∈ L, t ≠ p → 0 ≤ val w t) (strict : Bool)
    (some_pos : strict = true → ∃ t ∈ L, 0 < val w t) :
    TrueSign w (reverse p) strict := by
  have forced (somewhere : ∃ t ∈ L, 0 < val w t) : val w p < 0 := by
    obtain ⟨t,ht,neg⟩ := bal.mp somewhere
    by_cases e : t = p
    · exact e ▸ neg
    exact (neg.not_ge (others t ht e)).elim
  unfold TrueSign
  rw [val_reverse]
  cases strict
  · change 0 ≤ -val w p
    rw [neg_nonneg]
    by_contra! pos
    exact pos.not_ge (forced ⟨p,hp,pos⟩).le
  · exact neg_pos.mpr (forced (some_pos rfl))

private theorem run_sound (fit : Fits w f) (covers : f.covers = true) (hb : b ∈ batches)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (proof : List Nat) (ok : Valid w K) (pass : run b f K proof = true) : False := by
  induction proof generalizing K with
  | nil => cases pass
  | cons c cs ih =>
    let L := line b f c
    have bal : Balanced w L := line_balanced w fit hb signed c
    let strict := L.any fun t => knows f K t true
    have some_pos (h : strict = true) : ∃ t ∈ L, 0 < val w t := by
      obtain ⟨t,ht,p⟩ := List.any_eq_true.mp h
      exact ⟨t,ht,read_known w fit covers ok t true p⟩
    simp only [run] at pass
    split at pass
    · obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨t,ht,neg⟩ := bal.mp (some_pos h)
      exact neg.not_ge (read_known w fit covers ok t false (List.all_eq_true.mp all t ht))
    · split at pass
      · contradiction
      next p eq =>
        obtain ⟨others,tail⟩ := Bool.and_eq_true_iff.mp pass
        refine ih ?_ tail
        intro l hl
        rcases List.mem_cons.mp hl with same | mem
        · subst l
          refine pivot_sound w bal p (List.mem_of_getElem? eq) ?_ strict some_pos
          intro t ht ne
          exact read_known w fit covers ok t false
            ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp others t ht)).resolve_left
              (fun he => ne (of_decide_eq_true he)))
        · exact ok l mem

/-- An accepted certificate rules out this exact positive-mass family on
the actual faces of every realization satisfying the listed signs. -/
theorem refutes_sound (hb : b ∈ batches) (proof : List Nat)
    (pass : refutes b f proof = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B)) :
    ¬ Fits w f := by
  intro fit
  obtain ⟨covers,checked⟩ := Bool.and_eq_true_iff.mp pass
  exact run_sound w fit covers hb signed proof (by simp [Valid]) checked

abbrev Certificates := List (Family × List Nat)

def accepted (b : LawBatch) (cs : Certificates) : Bool :=
  cs.all fun c => refutes b c.1 c.2

def ruledOut (cs : Certificates) (g : Family) : Bool :=
  cs.any fun c => c.1 == g

/-- All candidate laws may be excluded directly. Otherwise each possible
first support family must admit a positive-mass anchor where no second
family is possible. The anchor may depend on the first family. -/
def blocked (cs : Certificates) (gs : List Family) : Bool :=
  gs.all fun g => ruledOut cs g || g.faces.any fun s =>
    gs.all fun t => ruledOut cs t || ruledOut cs { t with zero := s }

def Among (gs : List Family) : Prop := ∃ g ∈ gs, Fits w g

theorem ruledOut_sound {cs : Certificates} (hb : b ∈ batches) (all : accepted b cs = true)
    (pass : ruledOut cs f = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B)) :
    ¬ Fits w f := by
  obtain ⟨⟨g,p⟩,mem,eq⟩ := List.any_eq_true.mp pass
  change (g == f) = true at eq
  obtain rfl := eq_of_beq eq
  exact refutes_sound w hb p (List.all_eq_true.mp all _ mem) signed

theorem blocked_sound {cs : Certificates} {gs : List Family}
    (hb : b ∈ batches) (all : accepted b cs = true) (pass : blocked cs gs = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (first : Among w gs)
    (second : ∀ s, 0 < w.w s → ∃ v : WeightedFaces σ B r, Among v gs ∧
      ∀ i, resident s i = true → mixtureRate σ B r v.w i = 0) : False := by
  obtain ⟨g,mem,fit⟩ := first
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass _ mem) with bad | branch
  · exact ruledOut_sound w hb all bad signed fit
  obtain ⟨s,hs,test⟩ := List.any_eq_true.mp branch
  obtain ⟨v,⟨t,mt,ok⟩,zero⟩ := second s ((fit.exact_mass s).mp hs)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test _ mt) with bad | bad
  · exact ruledOut_sound v hb all bad signed ok
  · exact ruledOut_sound v hb all bad signed ⟨ok.exact_mass,ok.positive,ok.nonpositive,zero⟩

/-- A domain may include already refuted cases. Those can be shared by
multiple lists of candidates without repeating their proofs. -/
def Listed (cs : Certificates) (gs : List Family) : Prop :=
  Among w gs ∨ ∃ c ∈ cs, Fits w c.1

theorem listed_sound {cs : Certificates} {gs : List Family}
    (hb : b ∈ batches) (all : accepted b cs = true) (pass : blocked cs gs = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (first : Listed w cs gs)
    (second : ∀ s, 0 < w.w s → ∃ v : WeightedFaces σ B r, Listed v cs gs ∧
      ∀ i, resident s i = true → mixtureRate σ B r v.w i = 0) : False := by
  have reduce (v : WeightedFaces σ B r) (listed : Listed v cs gs) : Among v gs := by
    rcases listed with member | ⟨c,hc,hfit⟩
    · exact member
    exact (refutes_sound v hb c.2 (List.all_eq_true.mp all _ hc) signed hfit).elim
  apply blocked_sound w hb all pass signed (reduce w first)
  intro s hs
  obtain ⟨v,listed,zero⟩ := second s hs
  exact ⟨v,reduce v listed,zero⟩

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
