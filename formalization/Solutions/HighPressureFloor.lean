module
public import Solutions.HighLossLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scalar test for both dimensionless pressures
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Threshold (X s : ℝ) : Prop where
  base : 8 ≤ s
  growth : s ≤ 29/10*X
  logarithm : 169/500*s + log (101/50*s) + 1/2 ≤ X

variable (h : Zone d f w)
include h

theorem Zone.interior (hp : 0 < p) (hy : y ∈ levels) (hc : content f w p y ≤ scaledMass d)
    (hs : 8 ≤ s) (he : p*Sweep.reach f ≤ s) :
    distance y < 169/500*s + (log (261/125*s)+1)/2 := by
  have ht := probe_price h.valid h.speed hp hs he hy
  rw [MassDistance.defect] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (hc.trans h.mass.2) hp.le,he,
    mul_le_mul_of_nonneg_left h.reach hp.le,hp]

theorem Zone.center_scale (hs : Threshold (distance (f.z sLow)) s) :
    s ≤ center d f w*Sweep.reach f := by
  by_contra! he
  have hi := h.interior (center_pos h.near h.valid h.speed) (pivot_mem h.near h.valid h.speed)
    (pivot_content h.near h.valid h.speed).le hs.base he.le
  linarith only [hi,h.compare hs.base he.le hs.growth,join_logs hs.base,hs.logarithm]

theorem Zone.lower_scale (hp : TrialFlow.project d f w < center d f w)
    (hs : 8 ≤ s) (hx : 169/500*s + (log (261/125*s)+1)/2 ≤ distance (f.z sLow)) :
    s ≤ TrialFlow.project d f w*Sweep.reach f := by
  by_contra! he
  exact (h.interior (project_pos h.valid h.speed) (h.valid.level low_band)
    (order_below h.near h.valid h.speed hp).2 hs he.le).not_ge hx

theorem Zone.project_scale (hs : Threshold (distance (f.z sLow)) s) :
    s ≤ TrialFlow.project d f w*Sweep.reach f := by
  rcases lt_or_ge (TrialFlow.project d f w) (center d f w) with hp|hp
  · have hh := Real.log_nonneg (show 1 ≤ 39/20*s by linarith only [hs.base])
    exact h.lower_scale hp hs.base (by linarith only [join_logs hs.base,hs.logarithm,hh])
  exact (h.center_scale hs).trans (mul_le_mul_of_nonneg_right hp (Sweep.reach_pos h.valid).le)

end HighZone

end PeriodicFronts
