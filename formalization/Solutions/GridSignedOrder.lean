module
public import Solutions.GridSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparisons, positive parts and division by positive denominators
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {U V : Signed}

def Signed.le (U V : Signed) : Bool :=
  decide (U.plus.hi + V.minus.hi ≤ V.plus.lo + U.minus.lo)

def Signed.lt (U V : Signed) : Bool :=
  decide (U.plus.hi + V.minus.hi < V.plus.lo + U.minus.lo)

def Signed.part (U : Signed) : Band := U.plus - U.minus

def Signed.reduce (U : Signed) : Signed := ⟨U.part,(-U).part⟩

def Signed.over (U : Signed) (P : Band) : Signed := ⟨U.plus/P,U.minus/P⟩

def Signed.scale (U : Signed) (n o : ℕ) : Signed :=
  ⟨U.plus.scale n o,U.minus.scale n o⟩

theorem Covers.le (hu : Covers U x) (hv : Covers V y) (h : U.le V = true) : x ≤ y := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  obtain ⟨s,t,hc,hd,rfl⟩ := hv
  have he := (ha.add hd).le (hc.add hb) h
  linarith only [he]

theorem Covers.lt (hu : Covers U x) (hv : Covers V y) (h : U.lt V = true) : x < y := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  obtain ⟨s,t,hc,hd,rfl⟩ := hv
  have he := (ha.add hd).lt (hc.add hb) h
  linarith only [he]

theorem Covers.part (hu : Covers U x) : Hit U.part (max x 0) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact ha.clip hb

theorem Covers.reduce (hu : Covers U x) : Covers U.reduce x := by
  refine ⟨_,_,hu.part,hu.neg.part,?_⟩
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
  rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]

theorem Covers.over (hu : Covers U x) (hp : Hit P y) (h : 0 < P.lo) :
    Covers (U.over P) (x/y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact ⟨_,_,ha.div hp h,hb.div hp h,(sub_div _ _ _).symm⟩

theorem Covers.scale (hu : Covers U x) (n o : ℕ) :
    Covers (U.scale n o) (x*((n:ℝ)/o)) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact ⟨_,_,ha.scale n o,hb.scale n o,(sub_mul _ _ _).symm⟩

theorem Covers.sq (hu : Covers U x) : Covers (U*U) (x^2) := by
  rw [_root_.sq]
  exact hu.mul hu

end Grid

end PeriodicFronts
