module
public import Solutions.LongLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using the true exterior loss for a displacement estimate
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

variable (h : Region d f w) (hp : center d f w < TrialFlow.project d f w)
include h hp


theorem Region.factor :
    let p := TrialFlow.project d f w
    let l := lossAt d f w
    UpperPrice.factor f p l ∈ Icc (99/100*p*l) (p*l) := by
  have ht := mul_pos (project_pos h.valid h.speed) (h.loss_pos hp)
  have hz := h.valid.level low_band
  dsimp only [UpperPrice.factor]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h.crossing ht.le,
    mul_le_mul_of_nonneg_right hz.2.le ht.le,ht]

theorem Region.upper_test (hc : UpperPrice.criterion d f w (Ceiling.scaled d)
      (TrialFlow.project d f w) (lossAt d f w))
    (hk : 1-f.z sLow ≤ k*TrialFlow.project d f w*gap d)
    (hb : UpperPrice.gamma (Ceiling.scaled d) (UpperPrice.shift d f)
      (TrialFlow.project d f w) ≤ b)
    (ha : gap d*jump d f w ≤ a*lossAt d f w)
    (hu : gap d*jump d f w^2 ≤ u*lossAt d f w)
    (hs : 0 ≤ c) (hs' : 33/10+k/2 ≤ 199/100*c)
    (ht : c*(k*a^2+4*b*u) ≤ 9*(99/100)^2) :
    jump d f w ≤ 3*(TrialFlow.trial d f w).No := by
  have hq := project_pos h.valid h.speed
  have hl := h.loss_pos hp
  have hh := h.factor hp
  have hi := UpperPrice.gamma_pos (Ceiling.scaled_pos h.near.low)
    (UpperPrice.shift_pos h.near h.valid).le hq
  have he := quadratic_cost hq h.near.1 hl (sub_nonneg.mpr (h.valid.level low_band).2.le)
    hi.le hh.1 hh.2 hk hb (abs_nonneg _) ha hu hs (h.gain hk hs hs') ht
  have hv := (show 0 < 99/100*TrialFlow.project d f w*lossAt d f w by positivity).trans_le hh.1
  rw [UpperPrice.criterion,← mul_assoc] at hc
  exact absorb hv (abs_nonneg _) (CutCost.No_nonneg _ _ _) hc he

end LongRange

end PeriodicFronts
