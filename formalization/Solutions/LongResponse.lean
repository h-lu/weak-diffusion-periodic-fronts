module
public import Solutions.RationalFirst
public import Solutions.LowerSpreadBound
public import Solutions.ShortExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common scale for the observation and the pressure oscillation on long intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def height (T : ℝ) := 103/200*T^2
def price (T : ℝ) := 3/10*T^2
def threshold (T : ℝ) := 7/5*T
def scale (T : ℝ) := 12/5*T^4
def ratio (T : ℝ) := 19/20/T^3

theorem fourth (h : 8/3 ≤ T) : 50 ≤ T^4 := by
  have he := pow_le_pow_left₀ (by norm_num) h 4
  norm_num at he
  linarith only [he]

theorem square_lower (h : 8/3 ≤ T) : 7 ≤ T^2 := by
  have he := pow_le_pow_left₀ (by norm_num) h 2
  norm_num at he
  linarith only [he]

theorem height_pos (h : 8/3 ≤ T) : 0 < height T := by
  unfold height
  linarith only [square_lower h]

theorem height_sq (h : 8/3 ≤ T) : T^4/4+7/10 ≤ height T ^ 2 := by
  unfold height
  linarith only [fourth h]

theorem height_le (h : 8/3 ≤ T) : √(T^4/4+7/10) ≤ height T :=
  sqrt_le_iff.mpr ⟨(height_pos h).le,height_sq h⟩

theorem cap_price (h : 8/3 ≤ T) :
    RationalResponse.coeff (height T) (8/100) ≤ price T := by
  unfold RationalResponse.coeff price height
  linarith only [square_lower h]

theorem rate (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (h : 8/3 ≤ T) (hx : distance (f.z sLow) = T^4) :
    Caps d f w (4/5) (price T) := by
  refine caps_of_family hn hf hw hr
    (ObservationRate.located hn hf hw hr (height_pos h) ?_ (min_le_left _ _))
    (by norm_num) (cap_price h)
  refine ObservationRate.bound hn hf (left_mem_Icc.mpr (hf.level high_band).1)
    (le_refl (1/2:ℝ)) ?_
  have hz := hf.level low_band
  have hl := log_le_log (add_pos_of_pos_of_nonneg one_pos hz.1)
    (show 1+f.z sLow ≤ 2 by linarith only [hz.2])
  rw [ObservationRate.square,hx,tailLog,add_zero,log_one]
  linarith only [height_sq h,hl,Real.log_two_lt_d9]

end LongRange

end PeriodicFronts
