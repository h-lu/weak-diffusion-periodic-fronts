module
public import Solutions.RadialCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A logarithmic barrier with integrable square and a nonzero central slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

open Green

theorem distance_zero : distance 0 = 0 := by simp [distance,anchored]

theorem distance_tendsto : Tendsto distance (𝓝[<] 1) atTop := by
  have hlim : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,mem_of_superset self_mem_nhdsWithin fun x hx => sub_pos.mpr hx⟩
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1:ℝ))
      (s := Iio 1))).const_sub 1
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ)<1 by norm_num),
    (tendsto_log_nhdsGT_zero.comp hlim).eventually (eventually_le_atBot (-2*b))] with x hx hl
  rw [distance_log hx]
  change log (1-x) ≤ -2*b at hl
  linarith only [hl,Real.log_nonneg (le_add_of_nonneg_right hx.1 : 1 ≤ 1+x)]

theorem distance_size (hx : x ∈ levels) : distance x ≤ 2*size x := by
  have ha := Real.log_le_sub_one_of_pos (size_pos hx)
  rw [size,power,Real.log_rpow (sub_pos.mpr hx.2)] at ha
  have hb := Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith [hx.1])
  rw [distance_log hx,size,power]
  linarith only [ha,hb,hx.2]

def wall (x : ℝ) := 1 + distance x ^ 2 - x
def wallSlope (x : ℝ) := 2*distance x/B x - 1

theorem wall_zero : wall 0 = 1 := by simp [wall,distance_zero]

theorem wall_pos (hx : x ∈ levels) : 0 < wall x := by
  unfold wall
  linarith only [sq_nonneg (distance x),hx.2]

theorem wall_le (hx : x ∈ levels) : wall x ≤ 5*size x^2 := by
  have hz := pow_le_pow_left₀ (distance_nonneg hx) (distance_size hx) 2
  unfold wall
  linarith only [hz,hx.1,size_one hx,size_le_square hx]

theorem wall_deriv (hx : x ∈ levels) : HasDerivAt wall (wallSlope x) x := by
  refine ((((distance_rate hx).pow 2).const_add 1).fun_sub (hasDerivAt_id' x)).congr_deriv ?_
  unfold wallSlope
  ring

theorem wall_cont : ContinuousOn wall levels :=
  fun _ hx => (wall_deriv hx).continuousAt.continuousWithinAt

theorem wall_integrable : IntegrableOn wall levels := by
  apply integrable_by_square (C := 5) wall_cont
  intro x hx
  rw [abs_of_pos (wall_pos hx)]
  exact wall_le hx

theorem wall_weight : IntegrableOn (fun x => x * wall x) levels := by
  apply integrable_by_square (C := 5) (continuous_id'.continuousOn.mul wall_cont)
  intro x hx
  rw [Pi.mul_apply,abs_of_nonneg (mul_nonneg hx.1 (wall_pos hx).le)]
  exact (mul_le_of_le_one_left (wall_pos hx).le hx.2.le).trans (wall_le hx)

end Radial

end PeriodicFronts
