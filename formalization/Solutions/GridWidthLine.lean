module
public import Solutions.GridBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A tangent bound for the exterior width on a pressure drop
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}

def localReserve (d : ℝ) (f : Shape) (u : ℝ) :=
  Plan.gap d + JointMass.tariff f*u^2

def widthLine (d : ℝ) (f : Shape) (u v p : ℝ) :=
  p*localReserve d f u + (1-f.z sLow)/2 + v^2/4

theorem reserve_pos (hn : Near d) (hf : f.Valid d) (u : ℝ) :
    0 < localReserve d f u :=
  add_pos_of_pos_of_nonneg hn.1 (mul_nonneg (JointMass.tariff_pos hf).le (sq_nonneg _))

theorem width_tangent (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hx : x ∈ Ico (f.z sLow) 1) (hu : CutCost.outerWidth d f w x ≤ u) (v : ℝ) :
    (1+v/2)*CutCost.outerWidth d f w x ≤ widthLine d f u v (press f w x) := by
  have hs := mul_pos (press_pos hf hw (outer_mem hf hx)) (JointMass.tariff_pos hf)
  have hm := CutCost.width_mem hn hf hw hx
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1.le hu 2) hs.le
  unfold widthLine localReserve
  linarith only [UpperPrice.outer_quadratic hn hf hw hx,he,hx.1,
    sq_nonneg (CutCost.outerWidth d f w x-v)]

theorem width_slide (hp : e < p)
    (hx : PowerHardy.drop f w e p x ∈ Icc (0:ℝ) 1)
    (h₀ : widthLine d f u v p ≤ (1+v/2)*T)
    (h₁ : widthLine d f u v e ≤ (1+v/2)*T*(1-τ)) :
    widthLine d f u v (press f w x) ≤ (1+v/2)*(T*(1-τ*PowerHardy.drop f w e p x)) := by
  have hz := PowerHardy.drop_mul (f := f) (w := w) hp x
  unfold widthLine at *
  linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_right h₁ hx.1,congrArg (fun a => a*localReserve d f u) hz]

end Grid

end PeriodicFronts
