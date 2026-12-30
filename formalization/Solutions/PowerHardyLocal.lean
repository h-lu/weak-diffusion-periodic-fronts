module
public import Solutions.PowerHardyBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Combining the quadratic width barrier with two endpoint inequalities
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {e : ℝ}

structure FitWidth (d : ℝ) (f : Shape) (e p τ T u v : ℝ) : Prop where
  pos : 0 < u
  cost : 0 ≤ v
  rate : p*JointMass.tariff f-1/4 ≤ v
  denom : 0 < 1-v*u
  cut : capLength d ≤ u ∨ p*gap d+(1-f.z sLow)/2 ≤ (1-v*u)*u
  start : p*gap d+(1-f.z sLow)/2 ≤ (1-v*u)*T
  finish : e*gap d+(1-f.z sLow)/2 ≤ (1-v*u)*T*(1-τ)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem local_cover (hp : e < p) (ht : ∀ x ∈ levels, e ≤ press f w x)
    (h : FitWidth d f e p τ T u v) : OneCover d f w e p τ T := by
  intro x hx hd
  have hh := drop_pos hp hd
  have hu := barrier hn hf hw hx hh h.pos h.rate h.cut
  have hv := (sub_le_sub_right (mul_le_mul_of_nonneg_right hh.le
    (JointMass.tariff_pos hf).le) _).trans h.rate
  have hm := width_linear hn hf hw hx hu h.cost hv
  have he := linear ⟨hd.le,drop_le hp (ht _ (outer_mem hf hx))⟩ h.start h.finish
  rw [drop_mul hp,sub_sub_cancel] at he
  exact le_of_mul_le_mul_left (hm.trans he) h.denom

theorem local_energy (hp : e < p) (h : OneCover d f w e p τ T)
    (hx : x ∈ Ico (f.z sLow) 1) (hd : 0 < drop f w e p x) :
    ((1-x)*slope f w e p x)^2 ≤ (1-τ*drop f w e p x) *
      (energy f e p T*(TrialFlow.trial d f w).outside x) := by
  have hz := add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1
  have hΔ := sub_pos.mpr hp
  have h₁ := mul_le_mul_of_nonneg_right (h x hx hd) (outside_nonneg hn hf hw hx)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hx.1)
    (sq_nonneg ((1-x)*deriv (press f w) x))
  rw [UpperPrice.width_gradient hn hf hw hx] at h₂
  rw [slope,mul_pow,div_pow,neg_sq,energy]
  field_simp
  linarith only [h₂.trans h₁]

end PowerHardy

end PeriodicFronts
