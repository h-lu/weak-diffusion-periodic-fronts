module
public import Solutions.TrialSameRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transfer of the payoff derivative through equality away from level zero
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

namespace Transfer
variable (e : SameShape f g)
include e
variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem speed_int (hi : IntegrableOn (restSpeed d f w (press f w)) levels) :
    IntegrableOn (restSpeed d g w (press g w)) levels := by
  rw [levels,integrableOn_Ico_iff_integrableOn_Ioo] at hi ⊢
  exact hi.congr_fun (fun _ hy => speed_eq e hf w hn hw hy) measurableSet_Ioo

theorem payoff_eq :
    payoffRate d f w (center d f w) (press f w) =
      payoffRate d g w (center d g w) (press g w) := by
  have he : edgeRate d f w (center d f w) (press f w 0) =
      edgeRate d g w (center d g w) (press g w 0) := by
    rw [edgeRate,edgeRate,← center_eq e,← h_eq e w zero_level]
    exact intervalIntegral.integral_congr fun _ hp => rate_eq e hf w hn hw
      (pos_interval (center_pos hn hf hw) (press_pos hf hw zero_level) hp)
      (right_mem_Ioc.mpr zero_lt_one)
  rw [payoffRate,payoffRate,he,levels,integral_Ico_eq_integral_Ioo,integral_Ico_eq_integral_Ioo]
  exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioo
    (fun _ hy => speed_eq e hf w hn hw hy))

end Transfer

end TrialFlow

end PeriodicFronts
