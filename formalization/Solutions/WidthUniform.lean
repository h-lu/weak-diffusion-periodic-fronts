module
public import Solutions.WidthData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform tail norm bound for the full range of near gaps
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

open Radial Moving

theorem estimate_algebra (hr : 0 ≤ r) (he : r ≤ ρ) (hρ : ρ ≤ 1)
    (h : 8*(2-r)*X ≤ ρ*(2-r/2)*(113+39*ρ) + 2*ρ*(2-r)*r + (1+ρ)*r^2) :
    8*X ≤ ρ*(113+119*ρ) := by
  have hh := hr.trans he
  have hl := he.trans hρ
  have hp : 1 ≤ 2-r := by linarith only [hl]
  have h₁ : 2-r/2 ≤ (2-r)*(1+ρ/2) := by
    linarith only [he,mul_nonneg hh (sub_nonneg.mpr hl)]
  have h₂ : (1+ρ)*r^2 ≤ 2*ρ^2*(2-r) :=
    (mul_le_mul (show 1+ρ ≤ 2 by linarith only [hρ]) (pow_le_pow_left₀ hr he 2)
      (sq_nonneg _) zero_le_two).trans (le_mul_of_one_le_right (by positivity) hp)
  have h₃ : (1+ρ/2)*(113+39*ρ) ≤ 113+115*ρ := by
    linarith only [mul_nonneg hh (sub_nonneg.mpr hρ)]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hp)
  linarith only [h,mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ ρ*(113+39*ρ) by positivity),h₂,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hh (zero_le_one.trans hp)),
    mul_le_mul_of_nonneg_left he (mul_nonneg hh (zero_le_one.trans hp))]

theorem tail_square (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) :
    8*tailNorm d (G t) w^2 ≤ capLength d*(113+119*capLength d) :=
  estimate_algebra (sub_nonneg.mpr ((ho.1 t).level low_band).2.le)
    (cap_exterior hn (ho.1 t)) (cap_spec hn).1.2.le (raw_estimate hn hw ho t)

theorem tail_uniform (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) :
    tailNorm d (G t) w^2 ≤ 29*capLength d := by
  have hρ := (cap_spec hn).1
  linarith only [tail_square hn hw ho t,mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2.le)]

end WidthBound

end PeriodicFronts
