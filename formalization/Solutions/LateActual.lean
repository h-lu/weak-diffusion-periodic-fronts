module
public import Solutions.LateAll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The combined observable in the actual trace space
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (hr : Regular f w) (hc : Cubic.Cut w c)
include hr hc

theorem opposed_signal (hv : v ∈ Icc 0 (f.z sLow)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let z := f.z sLow
    let F := TrialFlow.signal f w
    (a*supplement w F c - b*TraceCost.field f w v)^2 ≤
      (TrialFlow.trial d f w).Ni^2*(a^2*(diag z (f.z sHigh)+16/125) + b^2*diag z v) := by
  have hz := hf.level low_band
  have hp := (Ceiling.crossing_interior hn hf low_band).1
  have hx := crossing_mem hf high_band
  have hi := basic (regularity hr) hz hp (field_end hf _) hx hv ha hb
  rw [interior hf hr,field_signal hf w high_band] at hi
  let N := (TrialFlow.trial d f w).Ni
  have ht : 0 ≤ N^2*a^2 := by positivity
  dsimp only
  refine (average hc (signal_cont hf hw) ht hi ?_).trans_eq ?_
  · intro t hti htl
    have hd := Reset.Z_last_distance hf hn hti htl
    have hy := crossing_mem hf (level_mem hti)
    have hd' : distance (Reset.Z f t) - distance (f.z sHigh) ≤ 713/1000 := by
      linarith only [hd,htl]
    have he := opposed (regularity hr) hz hp (field_end hf _) hx hy hv
      (Reset.Z_bounds hf hti).1 hd' ha hb
    rw [interior hf hr,field_signal hf w high_band,field_signal hf w (level_mem hti)] at he
    unfold growth N
    unfold N at ht
    unfold Reset.Z at hd
    linarith only [he,mul_le_mul_of_nonneg_left hd ht]
  unfold N
  ring

end LateTrace

end PeriodicFronts
