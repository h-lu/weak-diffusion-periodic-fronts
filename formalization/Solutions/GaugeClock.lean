module
public import Solutions.GaugeSpeeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Matching observation increments first and then matching the field
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


def fieldTime (P J : Mode) (t : ℝ) := -P.e t/J.e t

def endpoint (P J : Mode) (Z : ℝ → ℝ) :=
  (P.change J (fieldTime P J)).read Z

def interpolate (I : Arc) (a u v t : ℝ) :=
  (1-I.phase a t)*u+I.phase a t*v

def riseTime (P J : Mode) (Z : ℝ → ℝ) (I : Arc) (a t : ℝ) :=
  (interpolate I a (endpoint P J Z I.start) (endpoint P J Z a) t -
    P.read Z t) / J.read Z t

def onArc (P J : Mode) (Z : ℝ → ℝ) (I : Arc) (a t : ℝ) :=
  if t ≤ a then riseTime P J Z I a t else fieldTime P J t

theorem field_zero (P : Mode) (ht : J.e t ≠ 0) :
    (P.change J (fieldTime P J)).e t = 0 := by
  simp only [Mode.change,fieldTime,div_mul_cancel₀ _ ht,add_neg_cancel]

theorem rise_read (P : Mode) (I : Arc) (a : ℝ) (ht : J.read Z t ≠ 0) :
    (P.change J (riseTime P J Z I a)).read Z t =
      interpolate I a (endpoint P J Z I.start) (endpoint P J Z a) t := by
  change P.read Z t + riseTime P J Z I a t * J.read Z t = _
  rw [riseTime,div_mul_cancel₀ _ ht,add_sub_cancel]

theorem rise_matches (P : Mode) (ht : J.read Z t ≠ 0)
    (hh : interpolate I a (endpoint P J Z I.start) (endpoint P J Z a) t =
      endpoint P J Z t) :
    riseTime P J Z I a t = fieldTime P J t := by
  rw [riseTime,hh,div_eq_iff ht]
  change (P.read Z t + fieldTime P J t * J.read Z t) - P.read Z t = _
  ring

theorem rise_start (P : Mode) (ht : J.read Z I.start ≠ 0) (a : ℝ) :
    riseTime P J Z I a I.start = fieldTime P J I.start :=
  rise_matches P ht (by simp [interpolate,Arc.phase_start])

theorem rise_end (P : Mode) (ht : J.read Z a ≠ 0) (hi : Incoming m η I a) :
    riseTime P J Z I a a = fieldTime P J a :=
  rise_matches P ht (by simp [interpolate,hi.phase_end])

theorem arc_land (P J : Mode) (Z : ℝ → ℝ) (I : Arc) (a : ℝ) (ht : t ≤ a) :
    onArc P J Z I a t = riseTime P J Z I a t :=
  if_pos ht

theorem arc_post (P : Mode) (ht : J.read Z a ≠ 0) (hi : Incoming m η I a) (hu : a ≤ t) :
    onArc P J Z I a t = fieldTime P J t := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [arc_land _ _ _ _ _ le_rfl,rise_end P ht hi]
  exact if_neg hu.not_ge


end Gauge

end PastFlow

end Attract

end PeriodicFronts
