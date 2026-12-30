module
public import Solutions.MixEnergyAbsorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The trace and potential at a high point of the weighted energy
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Scales
variable (D : Scales k K)

theorem center_bound (R : Envelope α k K) (F : Flow α k K l r) (he : 0 ≤ ε)
    (ht : t ∈ F.regular) (hx : x ∈ levels)
    (hm : ∀ y ∈ levels, D.quotient R ε (F.g t) y ≤ D.quotient R ε (F.g t) x) :
    |F.V t 0| ≤ K*D.amp (F.g t) x := by
  refine (F.center_le ht).trans (mul_le_mul_of_nonneg_left
    ((D.abs_Q _ _).trans ?_) D.K_pos.le)
  have h₀ := R.P_pos he (levels_open zero_level)
  have hp := R.P_pos he (levels_open hx)
  have hl : 0 ≤ D.quotient R ε (F.g t) x := div_nonneg (D.amp_nonneg _ _) hp.le
  refine ((div_le_iff₀ h₀).mp (hm 0 zero_level)).trans ?_
  exact (mul_le_mul_of_nonneg_left (R.P_min he (levels_open hx)) hl).trans_eq
    (div_mul_cancel₀ _ hp.ne')

theorem high_bound (R : Envelope α k K) (F : Flow α k K l r) (he : 0 < ε)
    (ht : t ∈ Icc l r) (hx : x ∈ levels)
    (hh : D.threshold R*F.budget R.γ t < clock R.γ l t*D.quotient R ε (F.g t) x) :
    D.penalty*shapePotential (F.g t) x^2 ≤ D.E (F.g t) x := by
  have hp := R.P_pos he.le (levels_open hx)
  rw [quotient,← mul_div_assoc,lt_div_iff₀ hp] at hh
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (D.threshold_high R)
    (F.budget_nonneg R.γ ht)) hp.le
  have hu := mul_le_mul_of_nonneg_left (R.potential_decay F he ht hx) D.penalty_pos.le
  have hi : D.penalty*|shapePotential (F.g t) x| ≤ D.amp (F.g t) x := by
    apply (mul_le_mul_iff_right₀ (clock_pos R.γ l t)).mp
    linarith only [hh,hv,hu]
  rw [← D.amp_sq,← sq_abs (shapePotential (F.g t) x),sq,← mul_assoc,sq (D.amp _ _)]
  exact mul_le_mul hi (D.abs_h _ _) (abs_nonneg _) (D.amp_nonneg _ _)

theorem strict_rate (R : Envelope α k K) (F : Flow α k K l r) (he : 0 < ε)
    (ht : t ∈ F.regular) (hx : x ∈ levels)
    (hh : D.threshold R*F.budget R.γ t < clock R.γ l t*D.quotient R ε (F.g t) x)
    (hp : 0 < D.E (F.g t) x)
    (hm : ∀ y ∈ levels, D.quotient R ε (F.g t) y ≤ D.quotient R ε (F.g t) x) :
    R.γ*D.E (F.g t) x+D.velocity F t x < D.amp (F.g t) x*D.linearSize (F.j t) x := by
  have hv := D.velocity_le F ht hx (D.center_bound R F he.le ht hx hm)
    (D.E_test R he.le (F.slice (F.incl ht)) (F.g_smooth ht) hx hm)
  linarith only [hv,D.high_bound R F he (F.incl ht) hx hh,hp,
    mul_le_mul_of_nonneg_right R.unit hp.le]

end Scales

end Mix

end PeriodicFronts
