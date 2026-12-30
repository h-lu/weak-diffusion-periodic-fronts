module
public import Solutions.DisplaceQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Expressing the displacement and velocity ceilings through the mass parameter
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Observation
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def ratio := sLow / width

theorem ratio_bounds :
    1792651/1000000 < ratio ∧ ratio < 1792652/1000000 := by
  have h : 0 < width := Cubic.width_pos
  rw [ratio,lt_div_iff₀ h,div_lt_iff₀ h,show width = 4*(1/√10) from Cubic.width_eq,
    fold_values.1,two_inv_root]
  constructor <;> linarith only [Cubic.inv_bounds.1,Cubic.inv_bounds.2]

variable (hn : Near d)
include hn

theorem balance : 4*scaledMass d + gap d = ratio := by
  have hd := (Reset.near_size hn).1
  unfold ratio scaledMass gap width
  rw [floorS,max_eq_left (neg_nonneg.mpr hd.le),abs_of_neg hd]
  ring

theorem gap_ratio : gap d * (2-capLength d)^2 = ratio * capLength d^2 := by
  rw [← balance hn]
  have h : scaledMass d * capLength d^2 = gap d * (1-capLength d) := (cap_spec hn).2
  linarith only [h]

theorem inner_ratio : scaledMass d * (2-capLength d)^2 = ratio * (1-capLength d) := by
  rw [← balance hn]
  have h : scaledMass d * capLength d^2 = gap d * (1-capLength d) := (cap_spec hn).2
  linarith only [h]

theorem ceiling : Ceiling.scaled d = 4/3 + 2/3 * (ratio + gap d) := by
  change 4/3 * (gap d + 1 + 2 * scaledMass d) = _
  rw [← balance hn]
  ring

theorem affine (hf : f.Valid d) : Sweep.reach f ≤ 16/15 + 8/5 * scaledMass d := by
  linarith only [reach_bound hn hf,sq_nonneg (Sweep.reach f - scaledMass d - 4/3)]

theorem reach_gap (hf : f.Valid d) : Sweep.reach f + 2/5 * gap d < 223/125 := by
  linarith only [affine hn hf,ratio_bounds.2,balance hn]

theorem tariff_gap (hf : f.Valid d) :
    JointMass.tariff f + 52191/250000 * gap d < 9311/10000 := by
  unfold JointMass.tariff
  linarith only [reach_gap hn hf]

end Observation

end PeriodicFronts
