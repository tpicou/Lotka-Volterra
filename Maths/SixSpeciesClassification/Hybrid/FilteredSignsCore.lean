import Mathlib.Basic.Real.Basic
import Lean.Util.CollectAxioms

/-! One direct sign argument for both sets of seven faces.
A, B, C, D, E each lack two species. F additionally lacks Z
relative to D, and H has the same residents as F plus X.
The only comparisons needed between faces are FH, FD, HD, HE. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredSigns
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Pattern where
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  E : ℕ
  F : ℕ
  H : ℕ
  U : Fin 6
  V : Fin 6
  W : Fin 6
  X : Fin 6
  Y : Fin 6
  Z : Fin 6

def p1706 : Pattern := ⟨15,39,54,60,29,56,57,5,4,3,0,1,2⟩
def p1723 : Pattern := ⟨29,15,39,54,60,50,58,1,5,4,3,0,2⟩

def Up (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) (m : ℕ) (i : Fin 6) :=
  0 < w m ∧ 0 < G m i

def Down (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) (m : ℕ) (i : Fin 6) :=
  0 < w m ∧ G m i < 0

structure Ordinary (p : Pattern) (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  dx : Up w G p.D p.X
  dy : Down w G p.D p.Y
  noF : ¬ 0 < w p.F
  noH : ¬ 0 < w p.H

structure Small (p : Pattern) (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  fx : Up w G p.F p.X
  fy : Down w G p.F p.Y
  fz : G p.F p.Z ≤ 0
  noD : ¬ 0 < w p.D
  noH : ¬ 0 < w p.H

structure Large (p : Pattern) (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  fx : Up w G p.F p.X
  fz : Down w G p.F p.Z
  hz : Up w G p.H p.Z
  loss : Down w G p.F p.Y ∨ Down w G p.H p.Y
  noD : ¬ 0 < w p.D

structure Signs (p : Pattern) (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  au : Up w G p.A p.U
  av : Down w G p.A p.V
  bv : Up w G p.B p.V
  bw : Down w G p.B p.W
  cw : Up w G p.C p.W
  cx : Down w G p.C p.X
  ey : Up w G p.E p.Y
  eu : Down w G p.E p.U
  alt : Ordinary p w G ∨ Small p w G ∨ Large p w G

structure RingRules (p : Pattern) (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  live : 0 < w p.A ∨ 0 < w p.B ∨ 0 < w p.C ∨ 0 < w p.D ∨ 0 < w p.E ∨ 0 < w p.F ∨ 0 < w p.H
  f1 : (0 < w p.B → Up w G p.B p.V) ∨ (0 < w p.C → Up w G p.C p.W)
  gainA : 0 < w p.A → Up w G p.A p.U ∨ Up w G p.A p.V
  gainB : 0 < w p.B → Up w G p.B p.V ∨ Up w G p.B p.W
  gainC : 0 < w p.C → Up w G p.C p.W ∨ Up w G p.C p.X
  gainD : 0 < w p.D → Up w G p.D p.X ∨ Up w G p.D p.Y
  gainE : 0 < w p.E → Up w G p.E p.Y ∨ Up w G p.E p.U
  gainF : 0 < w p.F → Up w G p.F p.X ∨ Up w G p.F p.Y ∨ Up w G p.F p.Z
  gainH : 0 < w p.H → Up w G p.H p.Y ∨ Up w G p.H p.Z
  pairFH : 0 < w p.F → 0 < w p.H → Up w G p.F p.X
  pairFD : 0 < w p.F → 0 < w p.D → Up w G p.F p.Z
  pairHD : 0 < w p.H → 0 < w p.D → Up w G p.H p.Z ∨ Up w G p.D p.X
  pairHE : 0 < w p.H → 0 < w p.E → Up w G p.H p.Z ∨ Up w G p.E p.U
  fallU : (Up w G p.A p.U ∨ Up w G p.E p.U) →
    Down w G p.A p.U ∨ Down w G p.E p.U
  fallV : (Up w G p.A p.V ∨ Up w G p.B p.V) →
    Down w G p.A p.V ∨ Down w G p.B p.V
  fallW : (Up w G p.B p.W ∨ Up w G p.C p.W) →
    Down w G p.B p.W ∨ Down w G p.C p.W
  fallX : (Up w G p.C p.X ∨ Up w G p.D p.X ∨ Up w G p.F p.X) →
    Down w G p.C p.X ∨ Down w G p.D p.X ∨ Down w G p.F p.X
  fallY : (Up w G p.D p.Y ∨ Up w G p.E p.Y ∨ Up w G p.F p.Y ∨ Up w G p.H p.Y) →
    Down w G p.D p.Y ∨ Down w G p.E p.Y ∨ Down w G p.F p.Y ∨ Down w G p.H p.Y
  fallZ : (Up w G p.F p.Z ∨ Up w G p.H p.Z) →
    Down w G p.F p.Z ∨ Down w G p.H p.Z

variable {p : Pattern} {w : ℕ → ℝ} {G : ℕ → Fin 6 → ℝ}

theorem Up.no_down {m : ℕ} {i : Fin 6} (a : Up w G m i) (b : Down w G m i) : False :=
  lt_asymm a.2 b.2

/-- F1 blocks the reverse orientation. A gain of X on D or F then forces
the whole chain, beginning with a loss of X on C. -/
theorem RingRules.signs (r : RingRules p w G) : Signs p w G := by
  have forceB (hb : 0 < w p.B) : Up w G p.B p.V := by
    rcases r.f1 with b | c
    · exact b hb
    rcases r.gainB hb with bv | bw
    · exact bv
    have cw := (r.fallW (.inl bw)).resolve_left bw.no_down
    exact False.elim ((c cw.1).no_down cw)
  have forceA (ha : 0 < w p.A) : Up w G p.A p.U := by
    rcases r.gainA ha with au | av
    · exact au
    have bv := (r.fallV (.inl av)).resolve_left av.no_down
    exact False.elim ((forceB bv.1).no_down bv)
  have forceE (he : 0 < w p.E) : Up w G p.E p.Y := by
    rcases r.gainE he with ey | eu
    · exact ey
    have au := (r.fallU (.inr eu)).resolve_right eu.no_down
    exact False.elim ((forceA au.1).no_down au)
  have zF (fz : Up w G p.F p.Z) : Down w G p.H p.Z :=
    (r.fallZ (.inl fz)).resolve_left fz.no_down
  have zH (hz : Up w G p.H p.Z) : Down w G p.F p.Z :=
    (r.fallZ (.inr hz)).resolve_right hz.no_down
  -- Every loss of Y forces an occupied gain of X at D or F.
  have viaY (y : Up w G p.D p.Y ∨ Up w G p.E p.Y ∨ Up w G p.F p.Y ∨ Up w G p.H p.Y) :
      Up w G p.D p.X ∨ Up w G p.F p.X := by
    rcases r.fallY y with dy | ey | fy | hy
    · exact .inl ((r.gainD dy.1).resolve_right (fun h => h.no_down dy))
    · exact False.elim ((forceE ey.1).no_down ey)
    · rcases r.gainF fy.1 with fx | up | fz
      · exact .inr fx
      · exact False.elim (up.no_down fy)
      · exact .inr (r.pairFH fy.1 (zF fz).1)
    · have hz := (r.gainH hy.1).resolve_left (fun h => h.no_down hy)
      exact .inr (r.pairFH (zH hz).1 hy.1)
  have viaD (hd : 0 < w p.D) : Up w G p.D p.X ∨ Up w G p.F p.X := by
    rcases r.gainD hd with dx | dy
    · exact .inl dx
    · exact viaY (.inl dy)
  have viaF (hf : 0 < w p.F) : Up w G p.D p.X ∨ Up w G p.F p.X := by
    rcases r.gainF hf with fx | fy | fz
    · exact .inr fx
    · exact viaY (.inr (.inr (.inl fy)))
    · exact .inr (r.pairFH hf (zF fz).1)
  have viaE (he : 0 < w p.E) : Up w G p.D p.X ∨ Up w G p.F p.X :=
    viaY (.inr (.inl (forceE he)))
  have viaA (ha : 0 < w p.A) : Up w G p.D p.X ∨ Up w G p.F p.X :=
    viaE (((r.fallU (.inl (forceA ha))).resolve_left (forceA ha).no_down).1)
  have viaB (hb : 0 < w p.B) : Up w G p.D p.X ∨ Up w G p.F p.X :=
    viaA (((r.fallV (.inr (forceB hb))).resolve_right (forceB hb).no_down).1)
  have start : Up w G p.D p.X ∨ Up w G p.F p.X := by
    rcases r.live with ha | hb | hc | hd | he | hf | hh
    · exact viaA ha
    · exact viaB hb
    · rcases r.gainC hc with cw | cx
      · exact viaB (((r.fallW (.inr cw)).resolve_right cw.no_down).1)
      · rcases (r.fallX (.inl cx)).resolve_left cx.no_down with dx | fx
        · exact viaD dx.1
        · exact viaF fx.1
    · exact viaD hd
    · exact viaE he
    · exact viaF hf
    · rcases r.gainH hh with hy | hz
      · exact viaY (.inr (.inr (.inr hy)))
      · exact viaF (zH hz).1
  have both (hf : 0 < w p.F) (hd : 0 < w p.D) : Up w G p.F p.X ∧ Up w G p.D p.X := by
    have hz := zF (r.pairFD hf hd)
    exact ⟨r.pairFH hf hz.1,(r.pairHD hz.1 hd).resolve_left (fun a => a.no_down hz)⟩
  have cx : Down w G p.C p.X := by
    rcases r.fallX (.inr start) with c | d | f
    · exact c
    · rcases start with dx | fx
      · exact False.elim (dx.no_down d)
      · exact False.elim ((both fx.1 d.1).2.no_down d)
    · rcases start with dx | fx
      · exact False.elim ((both f.1 dx.1).1.no_down f)
      · exact False.elim (fx.no_down f)
  have cw := (r.gainC cx.1).resolve_right (fun h => h.no_down cx)
  have bw := (r.fallW (.inr cw)).resolve_right cw.no_down
  have bv := forceB bw.1
  have av := (r.fallV (.inr bv)).resolve_right bv.no_down
  have au := forceA av.1
  have eu := (r.fallU (.inl au)).resolve_left au.no_down
  have ey := forceE eu.1
  refine ⟨au,av,bv,bw,cw,cx,ey,eu,?_⟩
  have y := r.fallY (.inr (.inl ey))
  by_cases hh : 0 < w p.H
  · have hz := (r.pairHE hh eu.1).resolve_right (fun h => h.no_down eu)
    have fz := zH hz
    have nd : ¬ 0 < w p.D := fun hd => (r.pairFD fz.1 hd).no_down fz
    have loss := (y.resolve_left (fun h => nd h.1)).resolve_left ey.no_down
    exact .inr (.inr ⟨r.pairFH fz.1 hh,fz,hz,loss,nd⟩)
  have nfz (fz : Up w G p.F p.Z) : False := hh (zF fz).1
  by_cases hf : 0 < w p.F
  · have nd : ¬ 0 < w p.D := fun hd => nfz (r.pairFD hf hd)
    have fx := start.resolve_left (fun h => nd h.1)
    have loss := (y.resolve_left (fun h => nd h.1)).resolve_left ey.no_down
    exact .inr (.inl ⟨fx,loss.resolve_right (fun h => hh h.1),
      le_of_not_gt (fun hp => nfz ⟨hf,hp⟩),nd,hh⟩)
  have dx := start.resolve_right (fun h => hf h.1)
  refine .inl ⟨dx,?_,hf,hh⟩
  rcases y with dy | loss | fy | hy
  · exact dy
  · exact False.elim (ey.no_down loss)
  · exact False.elim (hf fy.1)
  · exact False.elim (hh hy.1)

open Lean Elab Command in
run_cmd do
  for decl in #[``Up.no_down, ``RingRules.signs] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredSigns
