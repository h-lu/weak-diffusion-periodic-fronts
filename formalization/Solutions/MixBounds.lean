module
public import Solutions.MixSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds for the lower order terms from the two given derivatives
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem abs_level (hx : x ∈ openLevels) : |x| ≤ 1 := (abs_lt.mpr hx).le

theorem abs_B (hx : x ∈ openLevels) : |B x| ≤ 1 := by
  rw [abs_of_pos (B_pos hx)]
  exact B_le_one _

theorem abs_unit_mul (hx : |x| ≤ 1) (hy : |y| ≤ K) : |x*y| ≤ K := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg y) hx).trans hy

namespace Coeff
variable (hf : Coeff k K f) (hk : 0 < k) (hx : x ∈ openLevels)
include hf hx

theorem abs_dx : |dx f x| ≤ K :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (hf.bounds x hx)

theorem abs_dxx : |dxx f x| ≤ K :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (hf.bounds x hx)

include hk

theorem abs_value : |f x| ≤ K := by
  rw [abs_of_pos (hk.trans_le (hf.lower _ hx))]
  exact hf.upper _ hx

theorem drift_le : |drift f x| ≤ 3*K := by
  unfold drift
  rw [mul_assoc]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [hf.abs_dx hx,abs_unit_mul (abs_level hx) (hf.abs_value hk hx)]

theorem transport_le : |transport f x| ≤ 4*K := by
  unfold transport
  rw [mul_assoc 2 x]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul 2,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [hf.abs_dx hx,abs_unit_mul (abs_level hx) (hf.abs_value hk hx)]

theorem reaction_le : |reaction f x| ≤ 5*K := by
  unfold reaction
  rw [mul_assoc 2 (B x),mul_assoc 2 x]
  refine ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ?_
  rw [abs_mul 2,abs_mul 2,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [hf.abs_dxx hx,abs_unit_mul (abs_B hx) (hf.abs_value hk hx),
    abs_unit_mul (abs_level hx) (hf.abs_dx hx)]

theorem second_le : |deriv (deriv (fun y => B y^2*f y)) x| ≤ 19*K := by
  rw [diffusion_second hf.smooth hx,mul_assoc 6 x,sub_mul,mul_assoc 8,mul_assoc 4]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))).trans ?_
  have hs : |x^2| ≤ 1 := by rw [sq]; exact abs_unit_mul (abs_level hx) (abs_level hx)
  rw [abs_mul 6,abs_mul 8,abs_mul 4]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 6),
    abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith only [hf.abs_dxx hx,abs_unit_mul (abs_B hx) (hf.abs_value hk hx),
    abs_unit_mul hs (hf.abs_value hk hx),abs_unit_mul (abs_level hx) (hf.abs_dx hx)]

end Coeff

theorem Flow.center_le (F : Flow α k K l r) (ht : t ∈ F.regular) :
    |F.V t 0| ≤ K*|density (F.g t) 0| := by
  simp only [Flow.V,flux_eq]
  rw [show B 0 = 1 by norm_num [B],one_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((F.coeff ht).abs_value F.pos
    (levels_open zero_level)) (abs_nonneg _)

end Mix

end PeriodicFronts
