module
public import Solutions.RecurReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dimensionless displacement and transport of the signed observation form
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def reach (f : Shape) := disp f sHigh
def time (f : Shape) (w : ℝ → ℝ) := f.travel w / width
def frac (f : Shape) (s : ℝ) := disp f s / reach f

theorem reach_eq (f : Shape) : reach f = span f / width := rfl
theorem zero_frac (f : Shape) : frac f sLow = 0 := by simp [frac,disp_low]

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem reach_pos : 0 < reach f := disp_pos hf
theorem reach_ge : 1 ≤ reach f := (one_le_div width_pos).mpr (Ceiling.span_floor hf)
theorem frac_top : frac f sHigh = 1 := div_self (reach_pos hf).ne'
theorem frac_cont : ContinuousOn (frac f) band := (disp_cont hf).div_const _

theorem frac_mem (hs : s ∈ band) : frac f s ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (disp_nonneg hf hs) (reach_pos hf).le,(div_le_one (reach_pos hf)).mpr
    ((disp_inc hf).monotoneOn hs high_band hs.2)⟩

theorem spread (ht : t ∈ Icc (0:ℝ) 1) : t ≤ frac f (Cubic.level t) := by
  rw [frac,le_div_iff₀ (reach_pos hf),reach,disp,disp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [Reset.displacement hf ht]) width_pos.le

include hw

theorem time_pos : 0 < time f w := div_pos (hf.travel_pos hw) width_pos

theorem time_lower : 525/1000*reach f ≤ time f w := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have he := Radial.total_floor hf hc (F := fun _ => 1) continuousOn_const
    (fun _ _ => zero_le_one)
  simp only [mul_one,total,jac_total hf] at he
  rw [reach_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hc.positive.le
    (Radial.span_pos hf).le).trans he) width_pos.le

omit hf in
theorem form_band (F : ℝ → ℝ) :
    form w F = Cubic.W w 0 * F sLow - Cubic.W w 1 * F sHigh +
      ∫ t in (0:ℝ)..1, F (Cubic.level t) * deriv (Cubic.W w) t := by
  rw [form,Cubic.W,Cubic.level_zero,Cubic.W,Cubic.level_one,Reset.normalize]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  dsimp only
  rw [(Cubic.W_deriv hw ht).deriv]
  change Cubic.width * (deriv w (Cubic.level t) * F (Cubic.level t)) = _
  ring

end Sweep

end PeriodicFronts
