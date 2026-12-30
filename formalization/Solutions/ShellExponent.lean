module
public import Solutions.ShellLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine lower supports of the exponent in the scaled length
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def decay (l ρ : ℝ) := l * (1/2+l*(2-ρ)/24)

theorem decay_pos (hl : 0 ≤ l) (hρ : ρ ≤ 1) : 0 ≤ decay l ρ :=
  mul_nonneg hl (add_nonneg (by norm_num) (div_nonneg
    (mul_nonneg hl (by linarith only [hρ])) (by norm_num)))

theorem shell_scale (hp : 0 < p) (hD : 0 < H) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hh : factor*(p*ρ*H) ≤ l) :
    scale (factor*(p*(ρ*t)*(2-ρ*t)*H)) ≤ decay l ρ * (t*(2-ρ*t)) := by
  have hi := scaled hρ ht
  have h₀ : 0 ≤ t*(2-ρ*t) := mul_nonneg ht.1 (by linarith only [hi.2])
  have h₁ : t*(2-ρ*t) ≤ 2-ρ := by
    have ha : 0 ≤ 2-ρ-ρ*t := by linarith only [hρ.2,hi.2]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) ha]
  have hu := mul_nonneg factor_pos.le (mul_nonneg (mul_nonneg hp.le hρ.1) hD.le)
  have hl := hu.trans hh
  have hx := mul_le_mul_of_nonneg_right hh h₀
  have hy := hx.trans (mul_le_mul_of_nonneg_left h₁ hl)
  have hz := mul_nonneg hu h₀
  unfold scale decay
  linarith only [hx,mul_le_mul_of_nonneg_right hy hz,
    mul_le_mul_of_nonneg_left hx (hz.trans hy)]

theorem exponent_support (hp : 0 < p) (hD : 0 < H) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hh : factor*(p*ρ*H) ≤ l)
    (hu : 0 ≤ u) (hv : u ≤ decay l ρ * ρ + ρ^2/8)
    (ha : u*s^2 ≤ a) (hc : 2*decay l ρ - ρ/2 ≤ c+2*u*s) :
    -a-c*t ≤ ρ*t/2+(ρ*t)^2/8 - scale (factor*(p*(ρ*t)*(2-ρ*t)*H)) := by
  linarith only [shell_scale hp hD hρ ht hh,
    mul_le_mul_of_nonneg_right hv (sq_nonneg t),ha,mul_le_mul_of_nonneg_right hc ht.1,
    mul_nonneg hu (sq_nonneg (t-s))]

end ShellBound

end PeriodicFronts
