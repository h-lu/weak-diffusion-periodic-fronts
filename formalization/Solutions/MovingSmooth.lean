module
public import Solutions.MovingSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smoothness and the spatial pressure identity across the center
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
include hw hf hr

theorem moment_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (moment (n+1) f w) openLevels := by
  apply contDiffOn_infty.mpr
  intro j
  induction j generalizing n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (moment_deriv hw hf hr hx n).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen (s := openLevels) isOpen_Ioo]
    refine ⟨fun _ hx => (moment_deriv hw hf hr hx n).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hu := contDiffOn_infty.mp (hr.smooth.deriv_of_isOpen
      (m := ∞) isOpen_Ioo (by simp)) j
    exact ((contDiffOn_const (c := -↑(n+1 : ℕ)) |>.mul hu).mul (ih (n+1))).congr
      (fun _ hx => (moment_deriv hw hf hr hx n).deriv)

theorem first_open (hx : x ∈ openLevels) : moment 1 f w x = B x * f.mean w x := by
  rw [← moment_abs 1 w hr hx,first hw hf ⟨abs_nonneg _,abs_lt.mpr hx⟩]
  simp only [Shape.mean,Shape.P,B,sq_abs,slope_abs hr hx]

theorem mean_smooth : ContDiffOn ℝ ∞ (f.mean w) openLevels := by
  have hb : ContDiffOn ℝ ∞ B openLevels :=
    contDiffOn_const.sub (contDiffOn_id.pow 2)
  refine ((moment_smooth hw hf hr 0).div hb fun _ hx => (B_pos hx).ne').congr ?_
  intro x hx
  change _ = moment 1 f w x / B x
  rw [first_open hw hf hr hx,mul_div_cancel_left₀ _ (B_pos hx).ne']

theorem regular : Green.Smooth (f.mean w) :=
  fun _ hx => (mean_smooth hw hf hr).contDiffAt (isOpen_Ioo.mem_nhds (levels_open hx))

theorem pressure_diff (hx : x ∈ openLevels) :
    HasDerivAt (f.mean w) (deriv (f.mean w) x) x :=
  (((mean_smooth hw hf hr).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
    (by simp)).hasDerivAt

theorem pressure_twice (hx : x ∈ openLevels) :
    HasDerivAt (deriv (f.mean w)) (deriv (deriv (f.mean w)) x) x :=
  ((((mean_smooth hw hf hr).deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt
    (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem pressure_id (hx : x ∈ openLevels) :
    B x * deriv (f.mean w) x = 2*x*f.mean w x - moment 2 f w x * deriv f.u x := by
  have hd := (B_deriv x).fun_mul (pressure_diff hw hf hr hx)
  have he := (first_deriv hw hf hr hx).unique
    (hd.congr_of_eventuallyEq (f₁ := moment 1 f w) (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact first_open hw hf hr hy))
  linarith only [he]

theorem neumann : deriv (f.mean w) 0 = 0 := by
  simpa [B,slope_zero hr] using pressure_id hw hf hr (levels_open zero_level)

end Moving

end PeriodicFronts
