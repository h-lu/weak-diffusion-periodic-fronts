module
public import Solutions.TrialResponseLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The second and third signed terms as pressure endpoint contributions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem innerResponse_end (hp : 0 < p) :
    innerResponse f w p (f.z sLow) = (trial d f w).primitive p (f.z sLow) := by
  have hz := hf.level low_band
  rw [primitive_eq hf hw hp (left_mem_Icc.mpr hz.2.le),W_eq,raw_left hf hw hp,
    min_eq_right (cap_exterior hn hf),accumulated,innerResponse]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hz.1] at hx
  rw [weighted,cut_left (sub_pos.mpr hz.2) (by rw [sub_sub_cancel]; exact hx.2),one_mul]

theorem link_end :
    linkIntegral d f w (f.z sLow) = (trial d f w).second := by
  have hm := pos_interval (project_pos hf hw) (press_pos hf hw (hf.level low_band))
  change linkIntegral d f w (f.z sLow) =
    ∫ p in project d f w..press f w (f.z sLow),
      (trial d f w).primitive p 1 - (trial d f w).primitive p (f.z sLow)
  exact intervalIntegral.integral_congr fun p hp => by
    rw [link,innerResponse_end hn hf hw (hm hp)]

theorem link_start :
    edgeRate d f w (center d f w) (press f w 0) =
      (trial d f w).third + linkIntegral d f w 0 := by
  have hc := center_pos hn hf hw
  have hp := project_pos hf hw
  have hz := press_pos hf hw zero_level
  let F := fun p => (trial d f w).primitive p 1
  have hu : edgeRate d f w (center d f w) (press f w 0) =
      ∫ p in center d f w..press f w 0, F p :=
    intervalIntegral.integral_congr fun _ h => optRate_one hf hw (pos_interval hc hz h)
  have he : linkIntegral d f w 0 = ∫ p in project d f w..press f w 0, F p :=
    intervalIntegral.integral_congr fun _ _ => by
      rw [link,innerResponse,intervalIntegral.integral_same,sub_zero]
  rw [hu,he]
  exact (intervalIntegral.integral_add_adjacent_intervals (third_int hn hf hw)
    (((primitive_p hf hw hn (right_mem_Icc.mpr (hf.level low_band).2.le)).mono
      (pos_interval hp hz)).intervalIntegrable)).symm

end TrialFlow

end PeriodicFronts
