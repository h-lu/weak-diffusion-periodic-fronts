module
public import Solutions.AnchorFluctuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The observed pressure and the joint bounds on each actual response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace AnchorError
open Stationary Green TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def gradSize (f : Shape) (w : ℝ → ℝ) :=
  size (TraceCost.field f w) (f.z sLow)

def rate (f : Shape) (a : ℝ) :=
  min (312/1000) (min (291/1000-108/1000*a) ((246/1000+23/100*a) * √(TraceCost.span f)))

def Fits (f : Shape) (w : ℝ → ℝ) (a r : ℝ) : Prop :=
  a ∈ Icc (-(1/5:ℝ)) (543/1000) ∧
    |r - a*ShiftMode.high f w| ≤ rate f a * gradSize f w

theorem grad_nonneg (f : Shape) (w : ℝ → ℝ) : 0 ≤ gradSize f w := sqrt_nonneg _

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hr

theorem split_energy :
    (TrialFlow.trial d f w).Ni ^ 2 =
      gradSize f w ^ 2 + ∫ x in Ico 0 (f.z sLow), dev f w x ^ 2 := by
  rw [← interior hf hr,decompose (regularity hr) (hf.level low_band)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by
    rw [field_eq _ _ (short (hf.level low_band) hx)]

theorem high_grad : |ShiftMode.high f w| ≤ gradSize f w * √(TraceCost.span f) := by
  have hi := gap_short hf (regularity hr) low_band
  rw [gapSignal,obs,obs,field_end hf w,field_signal hf w high_band,zero_sub,abs_neg] at hi
  exact hi

include hn hw

theorem fluctuation_rate (hv : 0 < v) :
    |fluctuation f w (TraceCost.field f w) v| ≤ rate f (coefficient f w v) * gradSize f w := by
  have hu := regularity hr
  have hh := grad_nonneg f w
  have hl : |fluctuation f w (TraceCost.field f w) v| ≤ longRate f w v * gradSize f w :=
    long_error hn hf hw hv hu
  rw [rate,min_mul_of_nonneg _ _ hh,min_mul_of_nonneg _ _ hh]
  refine le_min (hl.trans (mul_le_mul_of_nonneg_right (long_cap hf hw hv) hh))
    (le_min (hl.trans (mul_le_mul_of_nonneg_right (long_rate_le hf hw hv) hh)) ?_)
  rw [mul_assoc,mul_comm (√(TraceCost.span f))]
  exact (short_error hf hw hv hu).trans (mul_le_mul_of_nonneg_right (short_rate_le hf hw hv)
    (mul_nonneg hh (sqrt_nonneg _)))

theorem response_fits (hp : 0 < p) (hx : x ∈ levels) :
    Fits f w (coefficient f w (velocity f w x p)) ((TrialFlow.trial d f w).response p x) := by
  have hv := velocity_pos hf hw (levels_open hx) hp
  refine ⟨coefficient_range hf hw hv,?_⟩
  rw [← response_field hf hw hp hx,response_split hf hw hv (regularity hr) (field_end hf w),
    field_signal hf w high_band,ShiftMode.high,add_sub_cancel_left]
  exact fluctuation_rate hn hf hw hr hv

end AnchorError

end PeriodicFronts
