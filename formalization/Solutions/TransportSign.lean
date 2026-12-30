module
public import Solutions.TransportCurrent
public import Solutions.RadialIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local inequality for the weighted density difference and source
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

def price (ε : ℝ) (h β j W P : ST) : ST := fun t x =>
  adjoint ε β W P t x * |h t x| + W t x * |j t x|

theorem soft_error (he : 0 < e) (c x : ℝ) :
    c * (soft e x - |x|) ≤ |c| * e := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (soft_abs _ _))]
  exact mul_le_mul_of_nonneg_left (by linarith only [soft_upper he x]) (abs_nonneg _)

theorem sign_error (he : 0 < e) (c x : ℝ) :
    c * (soft e x - Mix.Kato.sign e x*x) ≤ |c| * e := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (defect he _) (abs_nonneg _)

theorem Drift.pointwise (d : Drift ε h β j) (w : Test W P) (he : 0 < e)
    (ht : 0 < t) (x : ℝ) :
    productRate ε e h β j W P t x ≤ divergence ε e β W h t x +
      price ε h β j W P t x + loss ε β W P t x * e := by
  have ha := soft_error he (adjoint ε β W P t x) (h t x)
  have hb := sign_error he (W t x * spatialD β t x) (h t x)
  have hw := w.nn t ht x
  have hc := mul_le_mul_of_nonneg_left (second_ge he h t x) (mul_nonneg d.pos.le hw)
  have hj := mul_le_mul_of_nonneg_left ((le_abs_self
    (Mix.Kato.sign e (h t x) * j t x)).trans (Mix.abs_unit_mul (sign_le he _) le_rfl)) hw
  unfold adjoint at ha
  unfold productRate rate divergence first price loss adjoint
  linarith only [ha,hb,hc,hj]

theorem Drift.rate_joint (d : Drift ε h β j) (w : Test W P) (he : 0 < e) :
    ContinuousOn (Function.uncurry (productRate ε e h β j W P))
      (Ioi 0 ×ˢ (univ : Set ℝ)) :=
  (w.deriv.cont.mul ((soft_cont e).comp_continuousOn d.smooth.zero.cont)).add
    (w.smooth.zero.cont.mul (((sign_cont he).comp_continuousOn d.smooth.zero.cont).mul
      d.rate_reg.cont))

theorem Drift.amount_time (d : Drift ε h β j) (w : Test W P) (he : 0 < e)
    (ht : 0 < t) (l r : ℝ) :
    HasDerivAt (fun s => ∫ x in Icc l r, W s x * soft e (h s x))
      (∫ x in Icc l r, productRate ε e h β j W P t x) t := by
  refine Radial.average_deriv (F := fun s x => W s x * soft e (h s x))
    (D := productRate ε e h β j W P) isOpen_Ioi isCompact_Icc ht ?_
    ((d.rate_joint w he).mono (prod_mono Subset.rfl (subset_univ _))) ?_
  · exact fun s hs => ((w.smooth.zero.space hs).mul
      ((soft_cont e).comp (d.smooth.zero.space hs))).continuousOn
  exact fun _ hs x _ => d.time_deriv w he hs x

end Transport

end Attract

end PeriodicFronts
