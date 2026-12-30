module
public import Solutions.SignedDissipation
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A bounded ancient variance and differentiation on the negative half-line
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Green
variable {H D : ℝ → ℝ}

/-- The endpoint can be the final time of a finite interval. No right
derivative at time zero occurs anywhere in the proof. -/
theorem past_decay (hc : ContinuousOn H (Iic 0)) (hd : ∀ t < 0, HasDerivAt H (D t) t)
    (hn : ∀ t ≤ 0, 0 ≤ H t) (hb : ∀ t ≤ 0, H t ≤ b)
    (ha : 0 < a) (he : ∀ t < 0, D t ≤ -a * H t)
    (ht : t ≤ 0) : H t = 0 := by
  have hm : AntitoneOn H (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _) hc
    · rw [interior_Iic]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    rw [interior_Iic]
    intro r hr
    rw [(hd r hr).deriv]
    exact (he r hr).trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) (hn _ (le_of_lt hr)))
  refine le_antisymm (le_of_not_gt ?_) (hn t ht)
  intro hp
  let p := a * H t
  have hpos : 0 < p := mul_pos ha hp
  have hbp := hp.trans_le (hb _ ht)
  let r := t - (b+1)/p
  have hr : r < t := sub_lt_self _ (by positivity)
  have hi : Icc r t ⊆ Iic 0 := fun _ hx => hx.2.trans ht
  obtain ⟨x,hx,hdx⟩ := exists_deriv_eq_slope H hr (hc.mono hi)
    (fun z hz => (hd _ (hz.2.trans_le ht)).differentiableAt.differentiableWithinAt)
  have hx' := hx.2.trans_le ht
  have hv : D x ≤ -p := (he _ hx').trans (by
    unfold p
    rw [← neg_mul]
    exact mul_le_mul_of_nonpos_left (hm hx'.le ht hx.2.le) (neg_nonpos.mpr ha.le))
  rw [(hd _ hx').deriv] at hdx
  have hl := (div_le_iff₀ (sub_pos.mpr hr)).mp (hdx.symm.trans_le hv)
  have hu : -p * (t-r) = -(b+1) := by
    unfold r
    field_simp
    <;> ring
  linarith only [hl,hu,hp,hb r (hr.le.trans ht)]

/-- A common spatial majorant suffices for continuity up to time zero
and for the ordinary derivative at each strictly negative time. -/
theorem past_integral {F G : ℝ → ℝ → ℝ} {P R : ℝ}
    (hc : ∀ t ≤ 0, ContinuousOn (F t) levels)
    (hg : ∀ t ≤ 0, ContinuousOn (G t) levels)
    (hp : ∀ t ≤ 0, ∀ x ∈ levels, |F t x| ≤ P * size x^2)
    (hr : ∀ t ≤ 0, ∀ x ∈ levels, |G t x| ≤ R * size x^2)
    (hd : ∀ t ≤ 0, ∀ x ∈ levels,
      HasDerivWithinAt (fun s => F s x) (G t x) (Iic 0) t) :
    ContinuousOn (fun t => ∫ x in levels, F t x) (Iic 0) ∧
    ∀ t < 0, HasDerivAt (fun s => ∫ x in levels, F s x) (∫ x in levels, G t x) t := by
  have hi (t : ℝ) (ht : t ≤ 0) := integrable_by_square (hc _ ht) (hp _ ht)
  constructor
  · refine continuousOn_of_dominated (bound := fun x => P * size x^2)
      (fun _ ht => (hi _ ht).aestronglyMeasurable) (fun _ ht => ?_)
      (size_sq_integrable.const_mul _) ?_
    · exact LevelTransition.ae_level.mono (fun _ hx => by
        rw [Real.norm_eq_abs]
        exact hp _ ht _ hx)
    exact LevelTransition.ae_level.mono (fun _ hx =>
      fun _ ht => (hd _ ht _ hx).continuousWithinAt)
  intro t ht
  have ht' := Iio_mem_nhds ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun x => R * size x^2) ht' ?_ (hi t ht.le)
      ((hg t ht.le).aestronglyMeasurable measurableSet_Ico) ?_
      (size_sq_integrable.const_mul _) ?_).2
  · filter_upwards [ht'] with s hs
    exact (hi s (le_of_lt hs)).aestronglyMeasurable
  · filter_upwards [LevelTransition.ae_level] with x hx
    intro s hs
    rw [Real.norm_eq_abs]
    exact hr _ (le_of_lt hs) _ hx
  filter_upwards [LevelTransition.ae_level] with x hx
  exact fun s hs => (hd _ (le_of_lt hs) _ hx).hasDerivAt (Iic_mem_nhds hs)

end Reset

end PeriodicFronts
