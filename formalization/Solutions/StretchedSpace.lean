module
public import Solutions.JetInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spatial derivatives in the stretched coordinate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem stretch_mem (x : ℝ) : tanh x ∈ openLevels := ⟨neg_one_lt_tanh x,tanh_lt_one x⟩

theorem stretch_smooth : ContDiff ℝ ∞ tanh := by
  rw [show tanh = fun z => sinh z/cosh z from funext tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (cosh_pos x).ne'

theorem stretch_deriv (x : ℝ) : HasDerivAt tanh (B (tanh x)) x := by
  have hp := cosh_pos x
  refine (((hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) hp.ne').congr_deriv
    (show _ = B (tanh x) by rw [B,tanh_eq_sinh_div_cosh]; field_simp)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall tanh_eq_sinh_div_cosh

def stretchWeight (x : ℝ) := B (tanh x)

theorem stretchWeight_smooth : ContDiff ℝ ∞ stretchWeight :=
  contDiff_const.sub (stretch_smooth.pow 2)

theorem stretchWeight_deriv (x : ℝ) :
    HasDerivAt stretchWeight (-2*tanh x*B (tanh x)) x :=
  (B_deriv _).comp x (stretch_deriv x)

namespace SpaceJet
variable {ι : Type*}

theorem tanh_family (n : ℕ) : Through n (fun (_ : ι) => tanh) := by
  induction n with
  | zero =>
    exact Through.start (fun _ => stretch_smooth)
      (Growth.of_le one_pos (fun _ x => (abs_tanh_lt_one x).le))
  | succ n ih =>
    apply ih.succ
    rw [dx_succ']
    have he : dx 1 (fun (_ : ι) => tanh) =
        (fun _ _ => 1) - (fun _ => tanh)*(fun _ => tanh) := by
      ext i x
      rw [dx_one,(stretch_deriv x).deriv,B,sq]
      rfl
    rw [he]
    exact ((Through.const 1 n).sub (ih.mul ih)).bound _ le_rfl

theorem weight_family (n : ℕ) : Through n (fun (_ : ι) => stretchWeight) := by
  have he : (fun (_ : ι) => stretchWeight) =
      (fun _ _ => 1) - (fun _ => tanh)*(fun _ => tanh) := by
    ext i x
    rw [stretchWeight,B,sq]
    rfl
  rw [he]
  exact (Through.const 1 n).sub ((tanh_family n).mul (tanh_family n))

theorem smooth_partial {f : ST} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (dx 1 f)) := by
  have he : Function.uncurry (dx 1 f) =
      fun z => fderiv ℝ (Function.uncurry f) z (0,1) := by
    ext z
    rw [Function.uncurry_apply_pair,dx_one]
    exact (deriv_space_component (f := Function.uncurry f)
      (hf.differentiable (by simp) z)).deriv
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_space {f : ST} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (dx n f)) := by
  induction n with
  | zero => rwa [dx_zero]
  | succ n ih => rw [dx_succ]; exact smooth_partial ih

theorem commute {f g : ST} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (ht : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => dx n f s x) (dx n g t x) t := by
  induction n generalizing x with
  | zero => rw [dx_zero,dx_zero]; exact ht _ _
  | succ n ih =>
    rw [dx_succ n f,dx_succ n g]
    simp only [dx_one]
    have hs := smooth_space hf n
    have he := mixed_partials (f := Function.uncurry (dx n f)) (t := t) (x := x)
      hs.contDiffAt (Eventually.of_forall fun _ => hs.differentiable (by simp) _)
    refine he.congr_deriv ?_
    exact congrArg (fun u : ℝ → ℝ => deriv u x) (funext fun y => (ih y).deriv)

end SpaceJet
end PeriodicFronts
