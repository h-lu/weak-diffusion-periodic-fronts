module
public import Solutions.LowerTangent
public import Solutions.UpperObserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A shifted square root majorizes the reciprocal loss below the centre
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow Radial Moving UpperPrice
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem shifted (hp : 0 < p) (hy : p ≤ y) (hb : 0 ≤ b) :
    2*√p*(√y-√p) ≤ 2*√(p+b)*(√(y+b)-√(p+b)) := by
  have hh := hp.trans_le hy
  have hs := sq_sqrt hp.le
  have ht := sq_sqrt hh.le
  have hu := sq_sqrt (add_pos_of_pos_of_nonneg hp hb).le
  have he : √p*√y+b ≤ √(p+b)*√(y+b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq,mul_pow,mul_pow,hs,ht,hu,sq_sqrt (add_nonneg hh.le hb)]
    have hv := mul_nonneg hb (sq_nonneg (√y-√p))
    rw [sub_sq,hs,ht] at hv
    linarith only [hv]
  linarith only [he,hs,hu]

theorem compression (hp : 0 < p) (hy : p ≤ y) (hu : 2*√p*(√y-√p) ≤ u) :
    fraction p (y-p) ≤ (4/3)*fraction (4*p/3) u := by
  have hh := hp.trans_le hy
  have hd := sub_nonneg.mpr (sqrt_le_sqrt hy)
  have hv := mul_nonneg (show 0 ≤ 2*√p from by positivity) hd
  have hw := hv.trans hu
  have he : 0 ≤ (2*√p*(√y-√p))*(y+3*p) - 4*p*(y-p) := by
    have hs := sq_sqrt hp.le
    have ht := sq_sqrt hh.le
    calc
      _ ≤ 2*√p*(√y-√p)^3 := by positivity
      _ = _ := by
        rw [show (√y-√p)^3 = (√y-√p)*(y-2*√y*√p+p) by
          rw [pow_succ',sub_sq,ht,hs]]
        linear_combination 4*(√p*√y-√y^2+p)*hs - 4*p*ht
  rw [fraction,fraction,add_sub_cancel,← mul_div_assoc,div_le_div_iff₀ hh (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hu (show 0 ≤ y+3*p from by positivity)]

end LowerPrice

end PeriodicFronts
