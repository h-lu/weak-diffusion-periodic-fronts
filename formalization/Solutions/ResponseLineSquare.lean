module
public import Solutions.ResponseLineChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A response majorant affine in the square of the level
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseLine
open Stationary TrialFlow RationalResponse MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D E : Weight} {J : ℝ}

theorem ray (he : z^2*r = y^2) (hr : 0 ≤ r) (hu : u ≤ s*B z) :
    s*(1-r)+u*r ≤ s*B y := by
  unfold B at *
  linarith only [mul_le_mul_of_nonneg_right hu hr,congrArg (s*·) he]

theorem square_eval (D : Weight) (he : z^2*r = y^2) :
    D.eval 0*(1-r)+D.eval z*r = D.eval y := by
  unfold Weight.eval MeanTrace.density
  rw [← he]
  ring

theorem Fits.interior (h : Fits (D.eval 0) (D.eval z) c s t u v)
    (hz : 0 < z) (hy : y ∈ Icc 0 z) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ s*B z) (hv' : v ≤ t*B z) :
    c*factor (s*B y) (t*B y) ≤ D.eval y := by
  let r := y^2/z^2
  have hr : 0 ≤ r := by unfold r; positivity
  have he : z^2*r = y^2 := mul_div_cancel₀ _ (by positivity : z^2 ≠ 0)
  have hl : 0 ≤ 1-r := sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < z^2)).mpr (pow_le_pow_left₀ hy.1 hy.2 2))
  refine (mul_le_mul_of_nonneg_left (RationalResponse.mono ?_ ?_
    (ray he hr hu') (ray he hr hv')) hc).trans ?_
  · positivity
  · positivity
  exact (h.bound hs ht hu hv hl hr (sub_add_cancel 1 r)).trans_eq (square_eval D he)

end ResponseLine

end PeriodicFronts
