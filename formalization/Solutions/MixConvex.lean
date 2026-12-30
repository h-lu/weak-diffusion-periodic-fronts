module
public import Solutions.MixSoft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A convexity inequality for the smoothed modulus in divergence form
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

theorem H_first (he : 0 < e) (hf : Smooth f) (hx : x ∈ openLevels) :
    deriv (H e f) x = sign e (f x)*deriv f x :=
  (soft_deriv he (diff hf hx)).deriv

theorem H_identity (he : 0 < e) (hf : Smooth f) :
    EqOn (fun y => H e f y*deriv (H e f) y) (fun y => f y*deriv f y) openLevels := by
  intro y hy
  dsimp only
  rw [H_first he hf hy,← mul_assoc,H,sign,mul_div_cancel₀ _ (soft_pos he _).ne']

theorem H_second (he : 0 < e) (hf : Smooth f) (hx : x ∈ openLevels) :
    sign e (f x)*deriv (deriv f) x ≤ deriv (deriv (H e f)) x := by
  have hi := H_smooth he hf
  have hh := (H_identity he hf).deriv isOpen_Ioo hx
  rw [((diff hi hx).fun_mul (twice hi hx)).deriv,
    ((diff hf hx).fun_mul (twice hf hx)).deriv] at hh
  have hu : |deriv (H e f) x| ≤ |deriv f x| := by
    rw [H_first he hf hx]
    exact abs_unit_mul (sign_le he _) le_rfl
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,sq_abs] at hs
  rw [sign,div_mul_eq_mul_div,div_le_iff₀ (soft_pos he _)]
  rw [show soft e (f x) = H e f x from rfl]
  linarith only [hh,hs]

theorem product_second (hg : Smooth g) (hf : Smooth f) (hx : x ∈ openLevels) :
    deriv (deriv (fun y => g y*f y)) x = deriv (deriv g) x * f x +
      2*deriv g x*deriv f x + g x*deriv (deriv f) x := by
  have he : EqOn (deriv (fun y => g y*f y))
      (fun y => deriv g y*f y+g y*deriv f y) openLevels :=
    fun _ hy => ((diff hg hy).fun_mul (diff hf hy)).deriv
  rw [he.deriv isOpen_Ioo hx,(((twice hg hx).fun_mul (diff hf hx)).fun_add
    ((diff hg hx).fun_mul (twice hf hx))).deriv]
  ring

theorem diffusion_le (he : 0 < e) (hf : Smooth f) (hD : Smooth D) (hx : x ∈ openLevels)
    (hd : 0 ≤ D x) (hu : |deriv (deriv D) x| ≤ C) :
    sign e (f x)*deriv (deriv (fun y => D y*f y)) x ≤
      deriv (deriv (fun y => D y*H e f y)) x + C*e := by
  have hh : deriv (deriv D) x*(sign e (f x)*f x-H e f x) ≤ C*e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hu (defect he _) (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [product_second hD hf hx,product_second hD (H_smooth he hf) hx,H_first he hf hx]
  linarith only [hh,mul_le_mul_of_nonneg_left (H_second he hf hx) hd]

end Kato

end Mix

end PeriodicFronts
