module
public import Solutions.ShiftPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive correlation of two reciprocal profiles and a bound on the effective displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open CenterLaw

theorem reciprocal_order (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1/(u+a) - 1/(u+b)) * (1/(v+a) - 1/(v+b)) := by
  rcases le_total a b with he|he
  · exact mul_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl he)))
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl he)))
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl he)))
    (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl he)))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem mean_pos (hu : 0 < u) : 0 < mean f w 1 u :=
  (one_div_pos.mpr (denom_pos hf zero_le_one hu high_band)).trans_le (mean_bounds hf hw zero_le_one hu).1

theorem covariance (hu : 0 < u) (hv : 0 < v) :
    mean f w 1 u * mean f w 1 v ≤ product f w u v := by
  let p := mean f w 1 u
  let b := 1/p-u
  let q := 1/(v+b)
  have hp : 0 < p := mean_pos hf hw hu
  have hb : 0 ≤ b := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ hu).mp (mean_bounds hf hw zero_le_one hu).2))
  have he : 1/(u+b) = p := by rw [show u+b = 1/p by unfold b; ring,one_div_one_div]
  have ha := recip_cont hf zero_le_one hu
  have hc := recip_cont hf zero_le_one hv
  have hj : ContinuousOn (fun s => p*recip f 1 v s) band := continuousOn_const.mul hc
  have hk := pair_cont hf hu hv
  have hi : avg f w (fun s => p*recip f 1 v s) ≤
      avg f w (pair f u v - (fun s => q*recip f 1 u s + -(q*p))) := by
    apply avg_le hf hw hj (hk.sub ((continuousOn_const.mul ha).add continuousOn_const))
    intro s hs
    have hx := reciprocal_order hu hv (disp_nonneg hf hs) hb
    rw [he] at hx
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,pair,recip,one_mul]
    unfold q
    linarith only [hx]
  rw [avg_scale hf hw hc,avg_sub hf hw hk
    (show ContinuousOn (fun s => q*recip f 1 u s + -(q*p)) band from
      (continuousOn_const.mul ha).add continuousOn_const),avg_affine hf hw ha] at hi
  change p*mean f w 1 v ≤ product f w u v - (q*p + -(q*p)) at hi
  rwa [add_neg_cancel,sub_zero] at hi

theorem effective_cap (hu : 0 < u) (hv : 0 < v) :
    effective f w u v ≤ 1/mean f w 1 u := by
  rw [effective,div_le_div_iff₀ (product_pos hf hw hu hv) (mean_pos hf hw hu),one_mul,mul_comm]
  exact covariance hf hw hu hv

theorem effective_avg (hu : 0 < u) (hv : 0 < v) :
    effective f w u v ≤ u + avg f w (disp f) := by
  refine (effective_cap hf hw hu hv).trans ?_
  linarith only [jensen hf hw hu (mean_pos hf hw hu) rfl]

end ShiftMode

end PeriodicFronts
