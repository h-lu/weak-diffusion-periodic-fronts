module
public import Solutions.ResetEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cauchy's inequality on a closed level segment with a local density bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {g u v : ℝ → ℝ} {C : ℝ}
namespace Law
variable (h : Law d f w v)
include h

open Green Stationary

omit h in
theorem segment_square {r b m l D : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (hm : r ≤ m)
    (p : ℝ) : (2*r*D*l)*p - (r*D^2)*(1/b) ≤ l^2*(m*b*p^2) := by
  apply le_of_mul_le_mul_right _ hb
  rw [sub_mul,mul_assoc (r*D^2),one_div,inv_mul_cancel₀ hb.ne']
  linarith only [mul_nonneg hr (sq_nonneg (l*b*p-D)),
    mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (l*b*p))]

theorem segment_linear (hs : Slice u g C) (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hv : ∀ x ∈ Icc a b, r ≤ v x) (D l : ℝ) :
    2*r*D*l*(u b-u a) - r*D^2*(distance b-distance a) ≤ l^2 * energy v u := by
  let F := fun x => 2*r*D*l*u x - r*D^2*distance x
  let G := fun x => 2*r*D*l*deriv u x - r*D^2*(1/B x)
  have hi : Icc a b ⊆ levels := fun _ hx => ⟨ha.1.trans hx.1,hx.2.trans_lt hb.2⟩
  have hd {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt F (G x) x :=
    ((hs.regular.d (hi hx)).const_mul _).fun_sub ((distance_rate (hi hx)).const_mul _)
  have hc : ContinuousOn G (Icc a b) :=
    (continuousOn_const.mul (hs.regular.diff.cont.mono hi)).sub
      (continuousOn_const.mul (continuousOn_const.div B_cont.continuousOn
        (fun _ hx => (B_pos (levels_open (hi hx))).ne')))
  have hg := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show ContinuousOn F (Icc a b) from fun _ hx => (hd hx).continuousAt.continuousWithinAt)
    (fun _ hx => hd (Ioo_subset_Icc_self hx)) hg
  have hj := ((h.diss_cont hs.regular).mono hi).intervalIntegrable_of_Icc (μ := volume) hab
  have he := intervalIntegral.integral_mono_on hab hg (hj.const_mul (l^2))
    (fun x hx => segment_square hr (B_pos (levels_open (hi hx))) (hv x hx) (deriv u x))
  rw [hh,intervalIntegral.integral_const_mul] at he
  dsimp only [F] at he
  linarith only [he,mul_le_mul_of_nonneg_left (h.energy_segment hs ha hb hab) (sq_nonneg l)]

theorem segment (hs : Slice u g C) (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hv : ∀ x ∈ Icc a b, r ≤ v x) :
    r*(u b-u a)^2 ≤ energy v u * (distance b-distance a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  have hp := sub_pos.mpr (distance_inc ha hb hlt)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h.segment_linear hs ha hb hlt.le hr hv (u b-u a) (distance b-distance a)]

end Law

end Reset

end PeriodicFronts
