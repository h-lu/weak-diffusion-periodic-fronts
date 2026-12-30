module
public import Solutions.GridCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The weighted polynomial for exterior mass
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

def Polynomial.weighted (F : Polynomial) (P : Band) : Signed :=
  let A := F.const
  let B := F.linear
  let C := F.quadratic
  let K := F.cubic
  A.right (P*P) + ((B.right 4).scale 1 3).right (P*P*P) +
    (C.right 2-B.scale 1 2).right (P.pow 4) +
    ((K.right 16).scale 1 5-(C.right 8).scale 1 5).right (P.pow 5) +
    (C.scale 1 3-K.right 4).right (P.pow 6) +
    ((K.right 12).scale 1 7).right (P.pow 7) -
    (K.scale 1 4).right (P.pow 8)

variable {F : Polynomial}

theorem Coefficients.weighted (h : Coefficients F a b c k) (hp : Hit P x) :
    Covers (F.weighted P) (MassDistance.weighted a b c k x) := by
  obtain ⟨ha,hb,hc,hk⟩ := h
  have h₀ := ha.right hp.sq
  have h₁ := ((hb.left (numeral 4)).quot 3).right hp.cube
  have h₂ := ((hc.left (numeral 2)).sub (hb.quot 2)).right (hp.pow 4)
  have h₃ := (((hk.left (numeral 16)).quot 5).sub
    ((hc.left (numeral 8)).quot 5)).right (hp.pow 5)
  have h₄ := ((hc.quot 3).sub (hk.left (numeral 4))).right (hp.pow 6)
  have h₅ := ((hk.left (numeral 12)).quot 7).right (hp.pow 7)
  have h₆ := (hk.quot 4).right (hp.pow 8)
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₅ h₆
  exact (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅).sub h₆

def Polynomial.tail (F : Polynomial) (i : ℕ) := (massLog i).signed - F.weighted (atGrid i)

theorem Coefficients.tail (h : Coefficients F a b c k) (hi : i ≤ base) :
    Covers (F.tail i) (MassDistance.tail a b c k (val i)) :=
  (mass_log hi).signed.sub (h.weighted (grid i))

end Grid

end PeriodicFronts
