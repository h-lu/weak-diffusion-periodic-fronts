module
public import Solutions.GridProjectionTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-!
# Factoring a moving radius out of the shell estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem log_slope (hρ : 0 < ρ) (h : ρ ≤ r) (hr : r ≤ 1) :
    MassDistance.base ρ / ρ ≤ MassDistance.base r / r := by
  have hp := hρ.trans_le h
  have ha : 0 ≤ ρ/r := div_nonneg hρ.le hp.le
  have hb : 0 ≤ 1-ρ/r := sub_nonneg.mpr ((div_le_one hp).mpr h)
  have he := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-r/2 ∈ Ioi (0:ℝ) from by rw [mem_Ioi]; linarith only [hr])
    (show (1:ℝ) ∈ Ioi 0 from one_pos) ha hb (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show ρ/r*(1-r/2)+(1-ρ/r)*1 = 1-ρ/2 by field_simp; ring,
    Real.log_one,mul_zero,add_zero] at he
  unfold MassDistance.base
  rw [div_le_div_iff₀ hρ hp]
  have hi := mul_le_mul_of_nonneg_right he hp.le
  rw [mul_right_comm,div_mul_cancel₀ _ hp.ne'] at hi
  linarith only [hi]

def radial (a b c k ρ : ℝ) :=
  a + 4*b/3 + (2*c-b*ρ/2) + (16*k/5-8*c*ρ/5) +
    (c*ρ^2/3-4*k*ρ) + 12*k*ρ^2/7 - k*ρ^3/4

theorem weighted_scale (hρ : 0 < ρ) (a b c k : ℝ) :
    MassDistance.weighted (a/ρ) (b/ρ^2) (c/ρ^3) (k/ρ^4) ρ = ρ*radial a b c k ρ := by
  unfold MassDistance.weighted radial
  field_simp

end ScaledTail

end PeriodicFronts
