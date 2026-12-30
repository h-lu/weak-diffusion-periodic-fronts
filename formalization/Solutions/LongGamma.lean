module
public import Solutions.LongAbsorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients of the square root estimate on two ranges of exterior lengths
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem root_ratio (hC : 0 < C) (hp : 0 < p) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hv : 1/C+b ≤ a^2*(p+b)) :
    2*√(1/C+b)/√(p+b) ≤ 2*a := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [hv]

theorem gamma_all (hC : 0 < C) (hp : 0 < p) (hb : 0 ≤ b) (hc : 1/C ≤ p) :
    UpperPrice.gamma C b p ≤ C := by
  have hv := root_ratio hC hp hb zero_le_one
    (by linarith only [hc] : 1/C+b ≤ (1:ℝ)^2*(p+b))
  have ht : b/(p+b) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hp])
  rw [UpperPrice.gamma]
  linarith only [mul_le_mul_of_nonneg_left hv hC.le,mul_le_mul_of_nonneg_left ht hC.le]

theorem gamma_short (hC : 0 < C) (hu : C ≤ 13/5) (hc : 1/C ≤ 1)
    (hp : 90 ≤ p) (hb : 0 ≤ b) (he : b ≤ 3/40*p) :
    UpperPrice.gamma C b p ≤ 11/10 := by
  have hi : 0 < p := by linarith only [hp]
  have hv := root_ratio hC hi hb (by norm_num : (0:ℝ) ≤ 3/10)
    (by linarith only [hc,hp,hb,he])
  have ht : b/(p+b) ≤ 3/40 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hb,he])
  rw [UpperPrice.gamma]
  linarith only [hu,mul_le_mul_of_nonneg_left hv hC.le,mul_le_mul_of_nonneg_left ht hC.le]

variable (h : Region d f w)
include h


theorem Region.ceiling : Ceiling.scaled d ≤ 13/5 := by
  linarith only [ShortCrossing.volume_limit h.near,h.gap_bound]

theorem Region.small_shift (hs : 1-f.z sLow ≤ 3/20*TrialFlow.project d f w*gap d) :
    UpperPrice.shift d f ≤ 3/40*TrialFlow.project d f w := by
  rw [UpperPrice.shift,div_le_iff₀ (mul_pos two_pos (UpperPrice.reserve_pos h.near h.valid))]
  linarith only [hs,mul_le_mul_of_nonneg_left h.base (project_pos h.valid h.speed).le]

end LongRange

end PeriodicFronts
