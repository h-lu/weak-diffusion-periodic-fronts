module
public import Solutions.ShellSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational sufficient condition for the fixed comparison pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def price (d k : ℝ) := k / capLength d

theorem price_pos (hn : Near d) (hk : 0 < k) : 0 < price d k :=
  div_pos hk (cap_spec hn).1.1

theorem price_mul (hn : Near d) (k : ℝ) : price d k * capLength d = k :=
  div_mul_cancel₀ _ (cap_spec hn).1.1.ne'

theorem enough (hn : Near d) (hk : 0 < k)
    (hu : price d k * mass f w (price d k) (capLength d) ≤ capLength d * u)
    (hv : (2-capLength d)^2*u ≤ k*Observation.ratio) :
    mass f w (price d k) (capLength d) ≤ gap d := by
  have hp := price_pos hn hk
  have hz := (cap_spec hn).1.1
  have hm : 0 < 2-capLength d := by linarith only [(cap_spec hn).1.2]
  apply le_of_mul_le_mul_left _ hp
  refine hu.trans ?_
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  have he := congrArg (price d k * ·) (Observation.gap_ratio hn)
  have ht := congrArg (fun m => m * (Observation.ratio * capLength d)) (price_mul hn k)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hv hz.le]

theorem criterion (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hk : 0 < k) (hl : 0 ≤ l) (h : l ≤ k*(2-capLength d)*Sweep.reach f)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : capLength d ≤ 4*r-2*r^2)
    (hs : Supports l r a b c) (hx : x ∈ Icc (0:ℝ) 1)
    (hu : Slice a b c u 0 x) (hv : Slice a b c v x 1)
    (he : (2-capLength d)^2 * (area a b c u 0 x + area a b c v x 1)
      ≤ k*Observation.ratio) :
    mass f w (price d k) (capLength d) ≤ gap d := by
  rw [← price_mul hn k] at h
  exact enough hn hk
    (two_steps hf hw (price_pos hn hk) (EndGap.cap_mem hn) hl h hr hr' hs hx hu hv) he

end ShellBound

end PeriodicFronts
