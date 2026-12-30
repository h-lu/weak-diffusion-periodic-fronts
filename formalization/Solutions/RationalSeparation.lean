module
public import Solutions.RationalThird
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic improvement to the global pressure oscillation estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem complete (hX : 0 < X) (x : ℝ) : x - x^2/X ≤ X/4 := by
  rw [sub_le_comm,le_div_iff₀ hX]
  linarith only [sq_nonneg (x-X/2)]

theorem separation_quarter (hz : z ∈ levels) (hp : 0 < z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) :
    TraceCost.separation z x y ≤ distance z/4+7/10 := by
  wlog h : y ≤ x generalizing x y
  · rw [sep_symm hz]
    exact this hy hx (le_of_not_ge h)
  rw [sep_eq hz hp hx hy,abs_of_nonneg (sub_nonneg.mpr
    (Reset.distance_inc.monotoneOn (shorter hz hy) (shorter hz hx) h))]
  have hu := complete (dist_pos hz hp) (firstCol z x - firstCol z y)
  have hl := log_le_log (add_pos_of_pos_of_nonneg one_pos hx.1)
    (show 1+x ≤ 2 by linarith only [hx.2,hz.2])
  have hv := log_nonneg (le_add_of_nonneg_right hy.1 : 1 ≤ 1+y)
  unfold firstCol tailLog at *
  linarith only [hu,hl,hv,Real.log_two_lt_d9]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem step (hr : Regular f w) (hy : y ∈ Icc 0 (f.z sLow)) :
    |press f w y - TrialFlow.project d f w| ≤
      √(distance (f.z sLow)/4+7/10) * (TrialFlow.trial d f w).Ni := by
  obtain ⟨x,hx,he⟩ := (project_spec (d := d) hf hw).1
  have hz := hf.level low_band
  rw [← he]
  have hi := Ni_nonneg d f w
  rcases hz.1.eq_or_lt with h|hp
  · rw [show y = x by linarith only [h,hx.1,hx.2,hy.1,hy.2],sub_self,abs_zero]
    exact mul_nonneg (sqrt_nonneg _) hi
  have hh := read_square (regularity hr) hz (stepTest (f.z sLow) y x)
  rw [read_step (regularity hr) hz (field_end hf _) hy hx,
    field_eq _ _ (shorter hz hy),field_eq _ _ (shorter hz hx),dev,dev,sub_sub_sub_cancel_right,
    interior hf hr] at hh
  have ht := Reset.distance_nonneg hz
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hi)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity),mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (separation_quarter hz hp hy hx) (sq_nonneg _))

end RationalResponse

end PeriodicFronts
