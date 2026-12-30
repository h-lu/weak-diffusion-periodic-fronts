module
public import Solutions.GridFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sharp lower and upper constraints on the displacement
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

theorem rearrange (ha : 0 < a) (hz : 0 < z) (hs : 0 < s) :
    z - ((s-1)/s/z + (s-1)/a) =
      (a*s*z^2 - (s-1)*(a+z*s))/(a*s*z) := by
  field_simp

theorem displace_lower (ha : 0 < a) (hz : 0 < z) (hs : 1 ≤ s)
    (hm : a ≤ m) (hy : z ≤ y)
    (he : m*s*y^2 ≤ (s-1)*(m+y*s))
    (hc : (t-1)*(a+z*t) ≤ a*t*z^2) : t ≤ s := by
  by_contra! ht
  have hu : 0 < s := by linarith only [hs]
  have hv := hu.trans ht
  have hh := ha.trans_le hm
  have hy' := hz.trans_le hy
  have hk : y ≤ (s-1)/s/y+(s-1)/m := by
    rw [← sub_nonpos, rearrange hh hy' hu]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)
  have hk' : (t-1)/t/z+(t-1)/a ≤ z := by
    rw [← sub_nonneg, rearrange ha hz hv]
    exact div_nonneg (sub_nonneg.mpr hc) (by positivity)
  have he' : (s-1)/s ≤ (t-1)/t := by
    rw [div_le_div_iff₀ hu hv]
    linarith only [ht]
  have h₁ := (div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr hs) hu.le) hz hy).trans
    (div_le_div_of_nonneg_right he' hz.le)
  have h₂ := (div_le_div_of_nonneg_left (sub_nonneg.mpr hs) ha hm).trans_lt
    (div_lt_div_of_pos_right (by linarith only [ht] : s-1 < t-1) ha)
  exact (add_lt_add_of_le_of_lt h₁ h₂).not_ge (hk'.trans (hy.trans hk))

theorem displace_upper (hs : 1 ≤ s) (ht : 1 ≤ t) (ha : a ≤ 1/2) (hm : m ≤ a)
    (he : (s-m)^2 ≤ s) (hc : t ≤ (t-a)^2) : s ≤ t := by
  by_contra! h
  have hh := pow_le_pow_left₀ (by linarith only [hs,ha] : 0 ≤ s-a)
    (sub_le_sub_left hm s) 2
  have hu : 0 < s+t-2*a-1 := by linarith only [ht,h,ha]
  linarith only [hh,he,hc,mul_pos (sub_pos.mpr h) hu]

end Grid

end PeriodicFronts
