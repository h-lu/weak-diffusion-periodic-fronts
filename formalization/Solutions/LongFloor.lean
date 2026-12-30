module
public import Solutions.LongLog
public import Solutions.MassDistanceJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass inside a long interval forces a large pressure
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

variable (h : Region d f w)
include h


theorem Region.interior_price (hp : 0 < p) (hy : y ∈ levels)
    (hx : 91/100*distance (f.z sLow) ≤ distance y)
    (ha : content f w p y ≤ scaledMass d) :
    11/6*distance (f.z sLow) ≤ p := by
  by_contra! hh
  let X := distance (f.z sLow)
  have hl : 50 ≤ X := h.long
  have hi : testPoint X ≤ y :=
    (Reset.distance_inc.le_iff_le (test_mem hl) hy).mp
      (by linarith only [test_distance hl,hx,hl])
  have he := MassDistance.remainder h.valid h.speed (test_mem hl) hy hi hp
  rw [MassDistance.defect] at he
  have hu : p*JointMass.tariff f ≤ 2*X := by
    linarith only [mul_le_mul_of_nonneg_left h.tariff hp.le,hh,hl]
  have hv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hi)
  have hb : (y-testPoint X)*(2*X) ≤ 1 := by
    have hX : 0 < X := by linarith only [hl]
    have hn : y-testPoint X ≤ 1/(2*X) := by rw [testPoint]; linarith only [hy.2]
    exact (le_div_iff₀ (by positivity)).mp hn
  have hc := mul_le_mul_of_nonneg_left (ha.trans (scaled_upper h.near)) hp.le
  linarith only [hc,he,hv,hb,hl,hx,hh,test_distance hl]

theorem Region.center_floor : 11/6*distance (f.z sLow) ≤ center d f w := by
  have hc := center_pos h.near h.valid h.speed
  have hy := pivot_mem h.near h.valid h.speed
  by_contra! ht
  have hi := mul_le_mul_of_nonneg_right ht.le (cap_spec h.near).1.1.le
  have hs : center d f w*capLength d ≤ 1/16 := by linarith only [hi,h.cap]
  have hu := pivot_short h.near h.valid h.speed hs
  have hv := gap_le h.valid h.speed h.basal
  have hl := mul_le_mul ht.le hv h.near.1.le (by have := h.dist_pos; positivity)
  have hz := h.valid.level low_band
  have hm : 1-pivot d f w ≤ 50*distance (f.z sLow)*(1-f.z sLow) := by
    linarith only [hu,hl,mul_nonneg h.dist_pos.le (sub_nonneg.mpr hz.2.le)]
  exact ht.not_ge (h.interior_price hc hy (compare hz hy h.long hm)
    (pivot_content h.near h.valid h.speed).le)

theorem Region.project_floor : 11/6*distance (f.z sLow) ≤ TrialFlow.project d f w := by
  rcases lt_or_ge (TrialFlow.project d f w) (center d f w) with hl|hl
  · exact h.interior_price (project_pos h.valid h.speed) (h.valid.level low_band)
      (by linarith only [h.long]) (order_below h.near h.valid h.speed hl).2
  exact h.center_floor.trans hl

end LongRange

end PeriodicFronts
