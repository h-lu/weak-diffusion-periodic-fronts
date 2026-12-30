module
public import Solutions.ScaledTailNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Grid evaluation after factoring out the cap radius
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
variable {S : Frame}
variable {s₀ t₀ j₀ : ℕ}
variable {m₀ c₀ q₀ x₀ l₀ : ℕ}

def Polynomial.radial (F : Polynomial) (P : Band) : Signed :=
  let B := F.linear
  let C := F.quadratic
  let K := F.cubic
  F.const + (B.right 4).scale 1 3 + (C.right 2-(B.right P).scale 1 2) +
    ((K.right 16).scale 1 5-((C.right 8).right P).scale 1 5) +
    ((C.right (P*P)).scale 1 3-(K.right 4).right P) +
    ((K.right 12).right (P*P)).scale 1 7 - (K.right (P*P*P)).scale 1 4

theorem Coefficients.radial {F : Polynomial} (h : Coefficients F a b c k)
    (hp : Hit P ρ) :
    Covers (F.radial P) (ScaledTail.radial a b c k ρ) := by
  obtain ⟨ha,hb,hc,hk⟩ := h
  have h₁ := (hb.left (numeral 4)).quot 3
  have h₂ := (hc.left (numeral 2)).sub ((hb.right hp).quot 2)
  have h₃ := ((hk.left (numeral 16)).quot 5).sub (((hc.left (numeral 8)).right hp).quot 5)
  have h₄ := ((hc.right hp.sq).quot 3).sub ((hk.left (numeral 4)).right hp)
  have h₅ := ((hk.left (numeral 12)).right hp.sq).quot 7
  have h₆ := (hk.right hp.cube).quot 4
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₅ h₆
  exact (((((ha.add h₁).add h₂).add h₃).add h₄).add h₅).sub h₆

theorem Hit.saving (hs : Hit Q s) (hp : Hit P ρ) :
    Covers (Q.lowerPoly.radial P) (ScaledTail.saving s ρ) :=
  hs.poly_low.radial hp

end Grid

end PeriodicFronts
