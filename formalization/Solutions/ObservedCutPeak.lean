module
public import Solutions.ObservedCutFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Peak tests with the same observation bound in both exterior contributions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedCut
open TrialFlow TraceCost ObservationRate Sweep CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {D : MeanTrace.Weight} {J : ℝ}

theorem obstruction (hp : Recur.Peak d w G) (hj : Global d (G 0) w J)
    (hC : 0 ≤ C) (hD : D.Fits ((G 0).z sLow) C)
    (hF : MeanTrace.Rows d (G 0) w D D k) (hm : MeanTrace.Edge d (G 0) w D D u)
    (he : MeanTrace.Payment d (G 0) w k u H) (ht : tailNorm d (G 0) w ≤ t) :
    (1-2*C)*EdgeGain.budget d ≤ (H+J*t)^2 := by
  have hi := MeanTrace.joint_bound (hp.occurs.1 0) hp.speed (occurs_regular hp.occurs hp.near.low hp.speed 0)
    hC hD hD hF hm
  refine necessary hp hj ?_ ht
  unfold MeanTrace.Payment MeanTrace.exterior at he
  dsimp only at hi he ⊢
  linarith only [hi,he]

theorem bill (h : |(TrialFlow.trial d f w).third| ≤
    q * |TrialFlow.project d f w - center d f w| * (TrialFlow.trial d f w).Ni)
    (h₀ : 0 ≤ q) (hj : |TrialFlow.project d f w - center d f w| ≤
      k * (TrialFlow.trial d f w).No) :
    MeanTrace.Payment d f w 0 0 (q*k) := by
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj h₀) (Ni_nonneg d f w)
  unfold MeanTrace.Payment MeanTrace.exterior
  dsimp only
  linarith only [(le_abs_self _).trans (h.trans hu)]

theorem exclude (hp : Recur.Peak d w G) (hj : Global d (G 0) w J)
    (hC : 0 ≤ C) (hD : D.Fits ((G 0).z sLow) C)
    (hF : MeanTrace.Rows d (G 0) w D D k) (hm : MeanTrace.Edge d (G 0) w D D u)
    (he : MeanTrace.Payment d (G 0) w k u H) (ht : tailNorm d (G 0) w ≤ t)
    (hs : (H+J*t)^2 < (1-2*C)*EdgeGain.budget d) : False :=
  hs.not_ge (obstruction hp hj hC hD hF hm he ht)

end ObservedCut

end PeriodicFronts
