module
public import Solutions.MeanTraceWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interpolating a common pressure between its two extreme values
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

def signedCost (a b x : ℝ) := max x 0 * a + max (-x) 0 * b

theorem between (hl : l ≤ u) (hr : u ≤ r) :
    ∃ t ∈ Icc (0:ℝ) 1, u = t*l + (1-t)*r := by
  rcases (hl.trans hr).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [hl,hr,he]⟩
  have hp := sub_pos.mpr he
  refine ⟨(r-u)/(r-l),⟨div_nonneg (sub_nonneg.mpr hr) hp.le,
    (div_le_one hp).mpr (sub_le_sub_left hl _)⟩,?_⟩
  field_simp
  ring

theorem extrema (hu : Smooth U) (hz : z ∈ levels) (hx : x ∈ Icc 0 z) :
    ∃ l ∈ Icc 0 z, ∃ r ∈ Icc 0 z, ∃ t ∈ Icc (0:ℝ) 1,
      U x = t*U l + (1-t)*U r ∧ ∀ y ∈ Icc 0 z, U l ≤ U y ∧ U y ≤ U r := by
  have hc : ContinuousOn U (Icc 0 z) :=
    fun y hy => (hu y (shorter hz hy)).continuousAt.continuousWithinAt
  obtain ⟨l,hl,hL⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ hc
  obtain ⟨r,hr,hR⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc
  obtain ⟨t,ht,he⟩ := between (hL hx) (hR hx)
  exact ⟨l,hl,r,hr,t,ht,he,fun _ hy => ⟨hL hy,hR hy⟩⟩

theorem convex_cost (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Icc (0:ℝ) 1) (he : u = t*l + (1-t)*r) (hl : l ≤ y) (hr : y ≤ r) :
    signedCost a b (y-u) ≤ t*(a*(y-l)) - (1-t)*(b*(y-r)) := by
  have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr hl)
  have h₂ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hr)
  have hp : max (y-u) 0 ≤ t*(y-l) := max_le (by linarith only [he,h₂]) h₁
  have hn : max (-(y-u)) 0 ≤ (1-t)*(r-y) := max_le (by linarith only [he,h₁]) h₂
  unfold signedCost
  linarith only [mul_le_mul_of_nonneg_right hp ha,mul_le_mul_of_nonneg_right hn hb]

theorem signed_abs (a x : ℝ) : signedCost a a x = |x| * a := by
  unfold signedCost
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,zero_mul,add_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_mul,zero_add]

end MeanTrace

end PeriodicFronts
