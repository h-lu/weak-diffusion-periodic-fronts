module
public import Solutions.LongGamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint lower bounds on the full exterior loss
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

def lossAt (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  UpperPrice.loss d f w (TrialFlow.project d f w) (TrialFlow.project d f w)

def jump (d : ℝ) (f : Shape) (w : ℝ → ℝ) := |TrialFlow.project d f w-center d f w|

theorem reciprocal (hn : Near d) : 1/Ceiling.scaled d ≤ 1 := by
  rw [div_le_iff₀ (Ceiling.scaled_pos hn.low),Ceiling.scaled]
  have he : 0 ≤ |d| / Plan.width := div_nonneg (abs_nonneg _) Cubic.width_pos.le
  linarith only [he,hn.1]

variable (h : Region d f w) (hp : center d f w < TrialFlow.project d f w)
include h hp


theorem Region.joint : JointMass.cost d f w ≤ lossAt d f w := by
  rw [lossAt,UpperPrice.loss,← mul_sub]
  exact JointMass.above h.near h.valid h.speed hp

theorem Region.loss : gap d * jump d f w ≤ lossAt d f w :=
  h.charge.trans (h.joint hp)

theorem Region.loss_pos : 0 < lossAt d f w :=
  (mul_pos h.near.1 (abs_pos.mpr (sub_ne_zero.mpr hp.ne'))).trans_le (h.loss hp)

theorem Region.tall_loss (hs : 3/20*TrialFlow.project d f w*gap d ≤ 1-f.z sLow) :
    gap d * jump d f w ≤ 1/12 * lossAt d f w := by
  have hz := (order_above h.near h.valid h.speed hp).1
  have hl : 27/2*gap d ≤ 1-f.z sLow := by
    linarith only [hs,mul_le_mul_of_nonneg_right h.project_large h.near.1.le]
  have hu : 12*gap d ≤ gap d+2*JointMass.radius d f w*scaledMass d := by
    rw [JointMass.radius,min_eq_left (sub_le_sub_left hz _)]
    linarith only [mul_le_mul hl h.mass (by norm_num)
      (sub_nonneg.mpr (h.valid.level low_band).2.le),h.near.1]
  have hv : 12*gap d*jump d f w ≤ JointMass.cost d f w :=
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg two_pos.le (JointMass.radius_pos h.near h.valid h.speed).le)
        (JointMass.mismatch_nonneg h.near h.valid h.speed)))
  linarith only [hv,h.joint hp]

theorem Region.short_loss (hs : 1-f.z sLow ≤ 3/20*TrialFlow.project d f w*gap d) :
    7/10*TrialFlow.project d f w*gap d ≤ lossAt d f w := by
  have hz := h.valid.level low_band
  have ht := scaled_mass_upper h.valid h.speed (project_pos h.valid h.speed)
    (show 1-f.z sLow ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩)
  rw [lossAt,UpperPrice.loss]
  linarith only [hs,ht]

end LongRange

end PeriodicFronts
