module
public import Solutions.WidthFraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two weighted square estimates with separate length caps
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem small_square (hρ : 0 < ρ) (_hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u+v ≤ ρ) :
    u*v^2 ≤ ρ*(77/200*ρ)^2 := by
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg v),
    mul_nonneg (sq_nonneg (3*v-2*ρ)) (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) hv) hρ.le),
    pow_nonneg hρ.le 3]

theorem negative (hρ : 0 < ρ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u+v ≤ ρ)
    (hy : 0 < y) (ha : 0 ≤ a) (hs : 0 ≤ s) (hc : Shrink c s)
    (he : v * exp (c/2*(v/ρ)) ≤ a*y) :
    u*v^2 ≤ ρ*y^2 * cost a (s*a/ρ) (77/200*ρ) y := by
  refine weighted hρ hu hv hy ha hs he ?_ (small_square hρ hu hv ht)
  have hi : v/ρ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv hρ.le,(div_le_one hρ).mpr (by linarith only [hu,ht])⟩
  have hl : u ≤ ρ*(1-v/ρ) := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hρ.ne']
    linarith only [ht]
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right hρ.le (hc _ hi))

theorem positive (hρ : 0 < ρ) (hu : u ∈ Icc 0 ρ) (hv : v ∈ Icc 0 ρ)
    (hy : 0 < y) (ha : 0 ≤ a) (hs : 0 ≤ s) (hc : Stretch c s)
    (he : v * exp (c/2*(v/ρ)) ≤ a*y) :
    u*v^2 ≤ ρ*y^2 * cost a (s*a/ρ) ρ y := by
  refine weighted hρ hu.1 hv.1 hy ha hs he ?_
    (mul_le_mul hu.2 (pow_le_pow_left₀ hv.1 hv.2 2) (sq_nonneg _) hρ.le)
  have hi : v/ρ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv.1 hρ.le,(div_le_one hρ).mpr hv.2⟩
  have hl := add_nonneg (exp_pos (-(c/2*(v/ρ)))).le (mul_nonneg hs hi.1)
  exact (mul_le_of_le_one_right hu.1 (pow_le_one₀ hl (hc _ hi))).trans hu.2

end WidthBound

end PeriodicFronts
