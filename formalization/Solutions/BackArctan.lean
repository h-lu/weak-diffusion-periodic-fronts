module
public import Solutions.ShareInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
/-!
# Using cumulative negative variation as the arctangent variable
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def inc (w : ℝ → ℝ) (t : ℝ) := Cubic.W w 0 - Cubic.W w t
def kernel (k x : ℝ) := 1 / (1+(x/k)^2)

variable (hc : Cut w c) (hk : 0 < k)
include hc

theorem inc_integral (ht : t ∈ Icc 0 c) :
    inc w t = ∫ u in (0:ℝ)..t, nMinus w u :=
  (hc.minus_segment le_rfl ht.2 ht.1).symm

theorem inc_bounds (ht : t ∈ Icc 0 c) :
    inc w t ∈ Icc 0 (37/100*√t) := by
  rw [inc_integral hc ht]
  exact ⟨intervalIntegral.integral_nonneg ht.1 (fun _ _ => nMinus_nonneg _ _),
    minus_root hc.speed ⟨ht.1,ht.2.trans hc.mem.2⟩⟩

theorem inc_deriv (ht : t ∈ Ioo 0 c) : HasDerivAt (inc w) (nMinus w t) t := by
  rw [hc.minus_before ht]
  exact (deriv_W hc.speed (Ioo_subset_Ioo le_rfl hc.mem.2 ht)).const_sub _

include hk

theorem arctan_integral :
    (∫ t in (0:ℝ)..c, kernel k (inc w t) * nMinus w t) = k * arctan (inc w c / k) := by
  have hi : ContinuousOn (inc w) (Icc 0 c) :=
    continuousOn_const.sub ((W_cont hc.speed).mono (Icc_subset_Icc le_rfl hc.mem.2))
  have hF : ContinuousOn (fun t => k*arctan (inc w t/k)) (Icc 0 c) :=
    continuousOn_const.mul (continuous_arctan.comp_continuousOn (hi.div_const _))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 c) :
      HasDerivAt (fun t => k*arctan (inc w t/k)) (kernel k (inc w t)*nMinus w t) t := by
    refine ((((inc_deriv hc ht).div_const k).arctan).const_mul k).congr_deriv ?_
    unfold kernel
    field_simp
  have hj : ContinuousOn (fun t => kernel k (inc w t)) (Icc 0 c) :=
    continuousOn_const.div (continuousOn_const.add ((hi.div_const k).pow 2))
      (fun t _ => by positivity)
  have hu := ((minus_int hc.speed).mono_set (Icc_subset_Icc le_rfl hc.mem.2)).continuousOn_mul
    hj isCompact_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.mem.1 hF hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.mem.1).mpr hu)]
  simp [inc]

end BackDecay

end PeriodicFronts
