module
public import Solutions.ShellChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A comparison pressure for the entire near interval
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

def basePrice (d : ℝ) := price d (18/25*(2-capLength d))

theorem base_pos (hn : Near d) : 0 < basePrice d :=
  price_pos hn (mul_pos (by norm_num) (by linarith only [(cap_spec hn).1.2]))

theorem base_identity (hn : Near d) :
    basePrice d * capLength d = 18/25*(2-capLength d) := price_mul hn _

theorem base_algebra (hρ : ρ ∈ Icc (0:ℝ) 1) :
    2-ρ ≤ 18/25*Observation.ratio*endValue (18/25*(2-ρ)*(2-ρ)) (3/10*ρ) := by
  have hp : 0 < 1-3/10*ρ := by linarith only [hρ.2]
  have hm : 0 < 2-ρ := by linarith only [hρ.2]
  have he : 0 < endValue (18/25*(2-ρ)*(2-ρ)) (3/10*ρ) :=
    mul_pos hp (by positivity)
  have hg : 179/100 ≤ Observation.ratio := by linarith only [Observation.ratio_bounds.1]
  refine le_trans (b := 18/25*(179/100)*endValue (18/25*(2-ρ)*(2-ρ)) (3/10*ρ)) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) he.le)
  unfold endValue
  linarith only [hρ.2,hρ.1,sq_nonneg (ρ-63/100),
    mul_nonneg (sub_nonneg.mpr hρ.2) (sq_nonneg (ρ-3/5))]

theorem base_test (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    mass f w (basePrice d) (capLength d) ≤ gap d := by
  have hρ := EndGap.cap_mem hn
  have hh : 0 < 2-capLength d := by linarith only [hρ.2]
  have hk : 0 < 18/25*(2-capLength d) := by positivity
  apply chord_test hn hf hw hk (mul_pos hk hh).le
    (le_mul_of_one_le_right (mul_pos hk hh).le (Sweep.reach_ge hf))
    (r := 3/10*capLength d)
  · exact ⟨mul_nonneg (by norm_num) hρ.1,by linarith only [hρ.2]⟩
  · linarith only [mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2),hρ.1]
  linarith only [mul_le_mul_of_nonneg_right (base_algebra hρ) hh.le]

end ShellBound

end PeriodicFronts
