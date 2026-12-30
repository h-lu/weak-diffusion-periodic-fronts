module
public import Solutions.CenterProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The effective velocity in the pressure secant is between the two endpoint velocities
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def effective (f : Shape) (w : ℝ → ℝ) (u v : ℝ) :=
  mean f w 1 v / product f w u v

def speedAt (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  effective f w (low f x) (comparison d f w x)

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem low_pos (hx : x ∈ levels) : 0 < low f x :=
  div_pos (hf.vel_pos low_band hx) width_pos

theorem pair_cancel (hu : 0 < u) (v : ℝ) (hs : s ∈ band) :
    (u+disp f s) * pair f u v s = recip f 1 v s := by
  rw [pair,← mul_assoc,recip,one_mul,mul_one_div,div_self (trial_den hf hu hs).ne',one_mul]

include hw

theorem effective_bounds (hu : 0 < u) (hv : 0 < v) :
    effective f w u v ∈ Icc u (u+disp f sHigh) := by
  have hp := product_pos hf hw hu hv
  rw [mem_Icc,effective,le_div_iff₀ hp,div_le_iff₀ hp,product,mean,
    ← avg_scale hf hw (pair_cont hf hu hv),← avg_scale hf hw (pair_cont hf hu hv)]
  have hw' := recip_cont hf zero_le_one hv
  constructor
  · refine avg_le hf hw (continuousOn_const.mul (pair_cont hf hu hv)) hw' ?_
    intro s hs
    rw [← pair_cancel hf hu v hs]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (disp_nonneg hf hs))
      (pair_pos hf hu hv hs).le
  · refine avg_le hf hw hw' (continuousOn_const.mul (pair_cont hf hu hv)) ?_
    intro s hs
    rw [← pair_cancel hf hu v hs]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl ((disp_inc hf).monotoneOn hs high_band hs.2)) (pair_pos hf hu hv hs).le

variable (hn : Near d)
include hn

theorem comparison_pos (hx : x ∈ levels) : 0 < comparison d f w x :=
  velocity_pos hf hw (levels_open hx) (center_pos hn hf hw)

theorem speed_bounds (hx : x ∈ levels) :
    speedAt d f w x ∈ Icc (low f x) (low f x+disp f sHigh) :=
  effective_bounds hf hw (low_pos hf hx) (comparison_pos hf hw hn hx)

theorem speed_secant (hx : x ∈ levels) :
    speedAt d f w x * (press f w x - center d f w) =
      center d f w * (comparison d f w x - low f x) := by
  have he := product_eq hf hw (low_pos hf hx) (comparison_pos hf hw hn hx)
  have hh : mean f w 1 (comparison d f w x) = center d f w * B x :=
    mean_velocity hf hw (levels_open hx) (center_pos hn hf hw)
  rw [unit_mean hf hw hx,hh,← sub_mul] at he
  rw [speedAt,effective,hh,div_mul_eq_mul_div,div_eq_iff
    (product_pos hf hw (low_pos hf hx) (comparison_pos hf hw hn hx)).ne']
  linarith only [congrArg (fun r => center d f w * r) he]

end CenterLaw

end PeriodicFronts
