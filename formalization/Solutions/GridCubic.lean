module
public import Solutions.GridSignedClip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed cubic and its primitive in the distance bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {U V : Signed}

structure Polynomial where
  const : Signed
  linear : Signed
  quadratic : Signed
  cubic : Signed

def Coefficients (F : Polynomial) (a b c k : ℝ) : Prop :=
  Covers F.const a ∧ Covers F.linear b ∧ Covers F.quadratic c ∧ Covers F.cubic k

def Polynomial.integral (F : Polynomial) (P : Band) : Signed :=
  let A := F.const
  let B := F.linear
  let C := F.quadratic
  let K := F.cubic
  (A+B+C+K).right P -
    ((B+C.right 2+K.right 3).scale 1 3).right (P*P*P) +
    ((C+K.right 3).scale 1 5).right (P.pow 5) -
    (K.scale 1 7).right (P.pow 7)

variable {F : Polynomial}

theorem Coefficients.integral (h : Coefficients F a b c k) (hp : Hit P x) :
    Covers (F.integral P) (MassDistance.primitive a b c k x) := by
  obtain ⟨ha,hb,hc,hk⟩ := h
  have h₀ := (((ha.add hb).add hc).add hk).right hp
  have h₁ := (((hb.add (hc.left (numeral 2))).add (hk.left (numeral 3))).quot 3).right hp.cube
  have h₂ := ((hc.add (hk.left (numeral 3))).quot 5).right (hp.pow 5)
  have h₃ := (hk.quot 7).right (hp.pow 7)
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃
  exact ((h₀.sub h₁).add h₂).sub h₃

end Grid

end PeriodicFronts
