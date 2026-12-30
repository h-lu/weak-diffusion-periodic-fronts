module
public import Solutions.MixWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differential bounds for the regularized test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem dx_power_le (hp : p ∈ Icc (0:ℝ) 1) (hx : x ∈ openLevels) :
    |dx (power p) x| ≤ 2*power p x := by
  rw [dx_power p hx,abs_mul,abs_of_pos (power_pos p hx)]
  apply mul_le_mul_of_nonneg_right _ (power_pos p hx).le
  rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi : |p| ≤ 1 := by rw [abs_of_nonneg hp.1]; exact hp.2
  linarith only [abs_unit_mul hi (abs_level hx)]

theorem dxx_power_le (hp : p ∈ Icc (0:ℝ) 1) (hx : x ∈ openLevels) :
    dxx (power p) x ≤ 6*power p x := by
  rw [dxx_power p hx]
  apply mul_le_mul_of_nonneg_right _ (power_pos p hx).le
  have hi : |p| ≤ 1 := by rw [abs_of_nonneg hp.1]; exact hp.2
  have hu := (le_abs_self _).trans (abs_unit_mul hi (abs_B hx))
  have hv := (le_abs_self _).trans (abs_unit_mul (abs_unit_mul hi hi)
    (abs_unit_mul (abs_level hx) (abs_level hx)))
  linarith only [hu,hv]

theorem dx_sum (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) (c : ℝ) :
    dx (fun y => f y+c*g y) x = dx f x+c*dx g x := by
  rw [dx_add hf (g := fun y => c*g y) (contDiffOn_const.mul hg) hx,dx_scale hg hx]

theorem dxx_sum (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) (c : ℝ) :
    dxx (fun y => f y+c*g y) x = dxx f x+c*dxx g x := by
  rw [dxx_add hf (g := fun y => c*g y) (contDiffOn_const.mul hg) hx,dxx_scale hg hx]

theorem dxx_const (c : ℝ) (hx : x ∈ openLevels) : dxx (fun _ => c) x = 0 :=
  (dx_congr (g := fun _ => 0) (fun y _ => dx_const c y) hx).trans (dx_const _ _)

theorem operator_sum (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) (c : ℝ) :
    operator (fun y => f y+c*g y) x = operator f x+c*operator g x := by
  unfold operator
  rw [dx_sum hf hg hx,dxx_sum hf hg hx]
  ring

namespace Envelope
variable (R : Envelope α k K)

theorem dx_W_le (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    |dx (R.W ε) x| ≤ 2*R.W ε x := by
  unfold W
  rw [dx_sum (power_smooth α) (power_smooth R.β) hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg he]
  linarith only [dx_power_le (Ioo_subset_Icc_self R.exponent) hx,
    mul_le_mul_of_nonneg_left (dx_power_le (p := R.β) ⟨R.β_pos.le,R.high.le⟩ hx) he]

theorem dxx_W_le (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    dxx (R.W ε) x ≤ 6*R.W ε x := by
  unfold W
  rw [dxx_sum (power_smooth α) (power_smooth R.β) hx]
  linarith only [dxx_power_le (Ioo_subset_Icc_self R.exponent) hx,
    mul_le_mul_of_nonneg_left (dxx_power_le (p := R.β) ⟨R.β_pos.le,R.high.le⟩ hx) he]

theorem dx_P_le (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    |dx (R.P ε) x| ≤ 2*R.P ε x := by
  unfold P
  rw [dx_sum (f := fun _ => 1+ε) contDiffOn_const (R.W_smooth ε) hx,dx_const,zero_add,
    abs_mul,abs_of_pos R.small]
  linarith only [he,mul_le_mul_of_nonneg_left (R.dx_W_le he hx) R.small.le]

theorem dxx_P_le (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    dxx (R.P ε) x ≤ 6*R.P ε x := by
  unfold P
  rw [dxx_sum (f := fun _ => 1+ε) contDiffOn_const (R.W_smooth ε) hx,dxx_const _ hx]
  linarith only [he,mul_le_mul_of_nonneg_left (R.dxx_W_le he hx) R.small.le]

theorem dxx_P_sq_le (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    dxx (fun y => R.P ε y^2) x ≤ 20*R.P ε x^2 := by
  rw [dxx_sq (R.P_smooth ε) hx]
  have hd := pow_le_pow_left₀ (abs_nonneg _) (R.dx_P_le he hx) 2
  rw [sq_abs] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left (R.dxx_P_le he hx) (R.P_pos he hx).le]

end Envelope

end Mix

end PeriodicFronts
