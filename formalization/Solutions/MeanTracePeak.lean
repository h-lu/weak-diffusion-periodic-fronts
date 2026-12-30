module
public import Solutions.MeanTraceResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary peak condition with simultaneous interior and exterior estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open TrialFlow TraceCost CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

variable {D E : Weight}

def exterior (d : ℝ) (f : Shape) (w : ℝ → ℝ) (k u : ℝ) :=
  k * (∫ y in Ico 0 (f.z sLow), JointMass.traffic f w (TrialFlow.project d f w) y) +
    u * JointMass.increment d f w

def Payment (d : ℝ) (f : Shape) (w : ℝ → ℝ) (k u H : ℝ) :=
  let b := TrialFlow.trial d f w
  b.third + exterior d f w k u*b.Ni ≤ H*b.Ni*b.No

theorem balanced (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (he : TrialFlow.project d f w = center d f w) : Payment d f w 0 0 0 := by
  obtain ⟨p,_,_,hh⟩ := third_mean hn hf hw
  simp only [Payment,hh,exterior,he,sub_self,zero_mul,zero_add,le_refl]

theorem displaced (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hne : TrialFlow.project d f w ≠ center d f w)
    (ht : (TrialFlow.trial d f w).third ≤
      q * |TrialFlow.project d f w - center d f w| * (TrialFlow.trial d f w).Ni)
    (hh : q * |TrialFlow.project d f w - center d f w| +
      k * JointMass.mismatch d f w + u * JointMass.increment d f w ≤
        H * (TrialFlow.trial d f w).No) : Payment d f w k u H := by
  unfold Payment exterior
  rw [JointMass.traffic_total hn hf hw hne]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (Ni_nonneg d f w)]

theorem necessary (hp : Recur.Peak d w G)
    (hC : 0 ≤ C) (hD : D.Fits ((G 0).z sLow) C) (hE : E.Fits ((G 0).z sLow) C)
    (hF : Rows d (G 0) w D E k) (hm : Edge d (G 0) w D E u)
    (he : Payment d (G 0) w k u H)
    (ht : tailNorm d (G 0) w ≤ t) :
    (1-2*C)*EdgeGain.budget d ≤ (H+ceiling (G 0)*t)^2 := by
  have hi := joint_bound (hp.occurs.1 0) hp.speed (occurs_regular hp.occurs hp.near.low hp.speed 0)
    hC hD hE hF hm
  refine WidthBound.necessary hp ?_ ht
  unfold Payment exterior at he
  dsimp only at hi he ⊢
  linarith only [hi,he]

theorem exclude (hp : Recur.Peak d w G)
    (hC : 0 ≤ C) (hD : D.Fits ((G 0).z sLow) C) (hE : E.Fits ((G 0).z sLow) C)
    (hF : Rows d (G 0) w D E k) (hm : Edge d (G 0) w D E u)
    (he : Payment d (G 0) w k u H)
    (ht : tailNorm d (G 0) w ≤ t)
    (hs : (H+ceiling (G 0)*t)^2 < (1-2*C)*EdgeGain.budget d) : False :=
  hs.not_ge (necessary hp hC hD hE hF hm he ht)

end MeanTrace

end PeriodicFronts
