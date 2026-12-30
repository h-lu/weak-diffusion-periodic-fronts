module
public import Solutions.TrialFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A sharp one-dimensional trace bound in the reciprocal tail coordinate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def reach (x : ℝ) := 1/(1-x)

theorem reach_deriv (hx : x < 1) :
    HasDerivAt reach (1/(1-x)^2) x := by
  unfold reach
  simpa only [one_div,neg_neg,mul_one] using!
    (((hasDerivAt_id' x).const_sub 1).inv (sub_pos.mpr hx).ne')

theorem reach_sub (hx : x < 1) (hz : z < 1) :
    reach x - reach z = (x-z)/((1-x)*(1-z)) := by
  have hx' := sub_pos.mpr hx
  have hz' := sub_pos.mpr hz
  unfold reach
  field_simp
  ring

theorem reach_linear {P E : ℝ → ℝ} (hm : 0 ≤ m) (hx : x ∈ Ico z 1)
    (hd : ∀ u ∈ Icc z x, HasDerivAt P (deriv P u) u)
    (hc : ContinuousOn (deriv P) (Icc z x))
    (he : IntervalIntegrable E volume z x)
    (hb : ∀ u ∈ Icc z x, m*(1-u)^2*(deriv P u)^2 ≤ E u)
    (D l : ℝ) :
    2*m*D*l*(P x-P z) - m*D^2*(reach x-reach z) ≤ l^2 * ∫ u in z..x, E u := by
  let F := fun u => 2*m*D*l*P u - m*D^2*reach u
  let G := fun u => 2*m*D*l*deriv P u - m*D^2*(1/(1-u)^2)
  have hl (u : ℝ) (hu : u ∈ Icc z x) := hu.2.trans_lt hx.2
  have hg (u : ℝ) (hu : u ∈ Icc z x) : HasDerivAt F (G u) u :=
    ((hd u hu).const_mul _).fun_sub ((reach_deriv (hl u hu)).const_mul _)
  have hgc : ContinuousOn G (Icc z x) :=
    (continuousOn_const.mul hc).sub (continuousOn_const.mul
      (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun _ hu => (sq_pos_of_pos (sub_pos.mpr (hl _ hu))).ne')))
  have hi := hgc.intervalIntegrable_of_Icc (μ := volume) hx.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (show ContinuousOn F (Icc z x) from fun _ hu => (hg _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => hg _ (Ioo_subset_Icc_self hu)) hi
  have hh := intervalIntegral.integral_mono_on hx.1 hi (he.const_mul (l^2))
    (fun u hu => (Reset.Law.segment_square hm (sq_pos_of_pos (sub_pos.mpr (hl u hu))) le_rfl
      (l := l) (D := D) (deriv P u)).trans (mul_le_mul_of_nonneg_left (hb _ hu) (sq_nonneg l)))
  rw [h,intervalIntegral.integral_const_mul] at hh
  unfold F at hh
  linarith only [hh]

theorem reach_trace {P E : ℝ → ℝ} (hm : 0 ≤ m) (hx : x ∈ Ico z 1)
    (hd : ∀ u ∈ Icc z x, HasDerivAt P (deriv P u) u)
    (hc : ContinuousOn (deriv P) (Icc z x))
    (he : IntervalIntegrable E volume z x)
    (hb : ∀ u ∈ Icc z x, m*(1-u)^2*(deriv P u)^2 ≤ E u) :
    m*(P x-P z)^2 ≤ (reach x-reach z) * ∫ u in z..x, E u := by
  rcases hx.1.eq_or_lt with h|h
  · rw [h]
    simp
  have hl : 0 < reach x-reach z := by
    rw [reach_sub hx.2 (h.trans hx.2)]
    exact div_pos (sub_pos.mpr h) (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (h.trans hx.2)))
  apply le_of_mul_le_mul_right _ hl
  linarith only [reach_linear hm hx hd hc he hb (P x-P z) (reach x-reach z)]

end TrialFlow

end PeriodicFronts
