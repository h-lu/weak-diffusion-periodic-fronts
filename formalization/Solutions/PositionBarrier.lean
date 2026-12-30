module
public import Solutions.ReferencePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An odd spatial barrier and its adjustable curvature
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {L u b : ℝ}

structure PositionBarrier (d L : ℝ) where
  a : ℝ
  b : ℝ
  r : ℝ
  amplitude : a = (2*referenceCap d+2)*(1+L)
  curvature : b = 4*a*(1+15/levelCut d)^2
  posA : 0 < a
  posB : 0 < b
  posR : 0 < r
  small : r*(1+2*b)*exp b ≤ min 1 (|d|/4)

namespace PositionBarrier

theorem exists_barrier (hs : floorS d < sLow) (hd : d ≠ 0) (hl : 0 < L) :
    Nonempty (PositionBarrier d L) := by
  let a := (2*referenceCap d+2)*(1+L)
  let b := 4*a*(1+15/levelCut d)^2
  have ha : 0 < a := by have := referenceCap_pos hs hd; unfold a; positivity
  have hb : 0 < b := by have := levelCut_pos hs; unfold b; positivity
  let r := min 1 (|d|/4) / ((1+2*b)*exp b)
  have hr : 0 < r := by have := abs_pos.mpr hd; unfold r; positivity
  refine ⟨a,b,r,rfl,rfl,ha,hb,hr,?_⟩
  rw [mul_assoc]
  exact (div_mul_cancel₀ _ (by positivity : (1+2*b)*exp b ≠ 0)).le

variable (w : PositionBarrier d L)

def G (y : ℝ) := w.r*y*exp (w.b*y^2)

def g (y : ℝ) := w.r*(1+2*w.b*y^2)*exp (w.b*y^2)

def k (y : ℝ) := w.r*(6*w.b+4*w.b^2*y^2)*exp (w.b*y^2)

def k₁ (y : ℝ) := w.r*(20*w.b^2+8*w.b^3*y^2)*exp (w.b*y^2)

theorem G_deriv (y : ℝ) : HasDerivAt w.G (w.g y) y := by
  refine (((hasDerivAt_id' y).const_mul w.r).fun_mul
    ((((hasDerivAt_id' y).fun_pow 2).const_mul w.b).exp)).congr_deriv ?_
  unfold g
  ring

theorem g_deriv (y : ℝ) : HasDerivAt w.g (y*w.k y) y := by
  have hv := (hasDerivAt_id' y).fun_pow 2
  refine ((((hv.const_mul (2*w.b)).const_add 1).const_mul w.r).fun_mul
    (hv.const_mul w.b).exp).congr_deriv ?_
  unfold k
  ring

theorem k_deriv (y : ℝ) : HasDerivAt w.k (y*w.k₁ y) y := by
  have hv := (hasDerivAt_id' y).fun_pow 2
  refine ((((hv.const_mul (4*w.b^2)).const_add (6*w.b)).const_mul w.r).fun_mul
    (hv.const_mul w.b).exp).congr_deriv ?_
  unfold k₁
  ring

theorem G_cont : Continuous w.G := continuous_iff_continuousAt.mpr fun y =>
  (w.G_deriv y).continuousAt

theorem g_cont : Continuous w.g := continuous_iff_continuousAt.mpr fun y =>
  (w.g_deriv y).continuousAt

theorem k_cont : Continuous w.k := continuous_iff_continuousAt.mpr fun y =>
  (w.k_deriv y).continuousAt

theorem k₁_cont : Continuous w.k₁ := by
  unfold k₁
  fun_prop

theorem g_pos (y : ℝ) : 0 < w.g y := by
  have := w.posR
  have := w.posB
  unfold g
  positivity

theorem g_lower (y : ℝ) : w.r ≤ w.g y := by
  have h := w.posB
  have he := Real.one_le_exp (x := w.b*y^2) (by positivity)
  have ha : 1 ≤ 1+2*w.b*y^2 := le_add_of_nonneg_right (by positivity)
  exact (le_mul_of_one_le_right w.posR.le ha).trans
    (le_mul_of_one_le_right (mul_nonneg w.posR.le (zero_le_one.trans ha)) he)

theorem g_upper (hy : y ∈ levels) : w.g y ≤ min 1 (|d|/4) := by
  have hh := w.posB
  have h₁ : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ hy.1 hy.2.le 2
  apply le_trans _ w.small
  have h₂ : w.b*y^2 ≤ w.b := mul_le_of_le_one_right hh.le h₁
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [h₂]) w.posR.le)
    (exp_le_exp.mpr h₂) (exp_pos _).le (by have := w.posR; positivity)

theorem G_upper (hy : y ∈ levels) : w.G y ≤ w.g y*y := by
  have hb := w.posB
  have hr := w.posR
  unfold G g
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hr.le (mul_nonneg hb.le
    (sq_nonneg y))) (exp_pos (w.b*y^2)).le) hy.1]

theorem k_lower (y : ℝ) : 2*w.b*w.g y ≤ w.k y := by
  have hb := w.posB
  have hr := w.posR
  unfold g k
  linarith only [mul_pos (mul_pos hr hb) (exp_pos (w.b*y^2))]

end PositionBarrier
end PeriodicFronts
