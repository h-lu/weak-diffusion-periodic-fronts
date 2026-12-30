module
public import Solutions.CubicMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Displacement from the two sheets at the lower fold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

theorem unit_square : (1/√10)^2 = (1/10:ℝ) := by
  rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]

theorem width_eq : width = 4*(1/√10) := by
  rw [width,fold_values.1,fold_values.2.1]
  ring

theorem left_base (h : Outer m p) : m sLow = eL :=
  R_left.injOn (h.2.2 _ low_band).2.1 le_rfl (h.2.2 _ low_band).1

theorem right_base (h : Outer m p) : p sLow = -(3/50) + 2*(1/√10) := by
  obtain ⟨a,b,hh,_,hb⟩ := scalar_outer
  rw [(h.unique hh).2 low_band,hb]
  ring

/-- The double root contributes a quadratic displacement. -/
theorem left_expansion (x : ℝ) :
    R (eL-x) - R eL = 30*(1/√10)*x^2 + 10*x^3 := by
  unfold R eL
  linear_combination 30*x*unit_square

theorem right_expansion (h : Outer m p) (x : ℝ) :
    R (p sLow-x) - R (p sLow) = 9*x - 60*(1/√10)*x^2 + 10*x^3 := by
  rw [right_base h]
  unfold R
  linear_combination 120*x*unit_square

theorem left_shift (h : Outer m p) (ht : t ∈ Icc (0:ℝ) 1) :
    eL - m (level t) ≤ (3652/10000)*√t := by
  let d := eL - m (level t)
  have hd : 0 ≤ d := sub_nonneg.mpr (h.2.2 _ (level_mem ht)).2.1
  have he := left_expansion d
  rw [show eL-d = m (level t) by unfold d; ring,(h.2.2 _ (level_mem ht)).1,
    level, width_eq, ← show R eL = sLow from rfl] at he
  have hsq : 30*d^2 ≤ 4*t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1/√10 by positivity)
    linarith only [he, pow_nonneg hd 3]
  change d ≤ _
  have hr := Real.sq_sqrt ht.1
  apply (sq_le_sq₀ hd (by positivity)).mp
  nlinarith only [hsq,hr,ht.1]

/-- The regular outer sheet moves by at least a fixed multiple of t. -/
theorem right_shift (h : Outer m p) (ht : t ∈ Icc (0:ℝ) 1) :
    width*t ≤ 9*(p sLow-p (level t)) := by
  let d := p sLow-p (level t)
  have hu : d ≤ 6*(1/√10) := by
    have hl := (h.2.2 _ (level_mem ht)).2.2.2
    unfold d
    rw [right_base h]
    unfold eR at hl
    linarith only [hl,inv_root.1]
  have he := right_expansion h d
  rw [show p sLow-d = p (level t) by unfold d; ring,(h.2.2 _ (level_mem ht)).2.2.1,
    (h.2.2 _ low_band).2.2.1,level] at he
  change width*t ≤ 9*d
  linarith only [he,mul_le_mul_of_nonneg_right hu (sq_nonneg d)]

end Cubic

end PeriodicFronts
