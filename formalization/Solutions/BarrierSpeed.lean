module
public import Solutions.IntervalCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Strict velocity of a potential contact between low visits
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace PositionBarrier
variable {L u v r z m : ℝ} (w : PositionBarrier d L)

structure Valid (ε : ℝ) : Prop where
  small : ε*w.a ≤ min 1 (|d|/4)
  first : ∀ u ∈ Icc 0 L, ∀ x ∈ Icc 0 u, ∀ y ∈ levels, ε*w.J₁ u x y ≤ w.g y
  second : ∀ u ∈ Icc 0 L, ∀ x ∈ Icc 0 u, ∀ y ∈ levels, -(w.b*w.g y) ≤ ε*w.J₂ u x y

theorem valid_small (hd : d ≠ 0) : Small fun ε _ => w.Valid ε := by
  obtain ⟨C,hC,hb⟩ := w.J_uniform
  have hr := w.posR
  have hk := w.posB
  have hs : 0 < min 1 (|d|/4) := by have := abs_pos.mpr hd; positivity
  rw [Plan.small_iff]
  filter_upwards [positive_params,(visc_zero.mul_const w.a).eventually_lt_const
    (by simpa using hs : (0:ℝ)*w.a < min 1 (|d|/4)),(visc_zero.mul_const C).eventually_lt_const
    (by simpa using hr : (0:ℝ)*C < w.r),(visc_zero.mul_const C).eventually_lt_const
      (by rw [zero_mul]; positivity : (0:ℝ)*C < w.b*w.r)] with p hp ha h₁ h₂
  refine ⟨ha.le,fun u hu x hx y hy => ?_,fun u hu x hx y hy => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hb u hu x hx y hy).1 hp.1.le).trans
      (h₁.le.trans (w.g_lower y))
  linarith only [mul_le_mul_of_nonneg_left (hb u hu x hx y hy).2 hp.1.le,h₂,
    mul_le_mul_of_nonneg_left (w.g_lower y) hk.le]

theorem wall_slope (hs : floorS d < sLow) (hx : 0 ≤ x)
    (hr : r * levelCut d ≤ 15*x+w.r) (hv : v ≤ r+2*w.g y) :
    v ≤ 2*(1+15/levelCut d)*(w.g y+x) := by
  have hc := levelCut_pos hs
  have hg := w.g_pos y
  apply le_of_mul_le_mul_right _ hc
  rw [show 2*(1+15/levelCut d)*(w.g y+x)*levelCut d =
    2*(levelCut d+15)*(w.g y+x) by field_simp]
  linarith only [hr,w.g_lower y,hg,mul_nonneg hx hc.le,hx,mul_le_mul_of_nonneg_right hv hc.le]

theorem strict_curvature (hs : floorS d < sLow) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r * levelCut d ≤ 15*x+w.r) (hv : v ≤ r+2*w.g y) (hp : 0 < v)
    (hm : y*(w.b*w.g y) ≤ m) :
    w.a*y*(w.g y/(w.g y+x)^2) ≤ m/v^2 := by
  have hg := w.g_pos y
  have ha := w.posA
  have hf := w.wall_slope hs hx hr hv
  have hi := pow_le_pow_left₀ hp.le hf 2
  have hv' : w.a*v^2 ≤ w.b*(w.g y+x)^2 := by
    rw [w.curvature]
    linarith only [mul_le_mul_of_nonneg_left hi ha.le]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv' (mul_nonneg hy hg.le),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (w.g y+x))]

theorem speed (hs : floorS d < sLow) (hd : d ≠ 0) (he : w.Valid ε)
    (hu : u ∈ Icc 0 L) (hx : x ∈ Icc 0 u) (hy : y ∈ levels)
    (hr : r*levelCut d ≤ 15*x+w.r) (hz : z ≤ referenceCap d)
    (hp : 0 < v) (hv : v = r+w.g y+ε*w.J₁ u x y)
    (hm : y*w.k y+ε*(y*w.J₂ u x y) ≤ m) :
    2*y ≤ m/v^2-2*y*z-w.Jt u x y := by
  have hg := w.g_pos y
  have ha := w.posA
  have hc := w.strict_curvature hs hx.1 hy.1 hr
    (show v ≤ r+2*w.g y by linarith only [hv,he.first _ hu _ hx _ hy]) hp
    (show y*(w.b*w.g y) ≤ m by
      linarith only [hm,mul_le_mul_of_nonneg_left (he.second _ hu _ hx _ hy) hy.1,mul_le_mul_of_nonneg_left (w.k_lower y) hy.1])
  have hi : 2*referenceCap d+2 ≤ w.a*(1/(w.g y+u)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (add_pos_of_pos_of_nonneg hg hu.1),w.amplitude]
    have := referenceCap_pos hs hd
    exact mul_le_mul_of_nonneg_left (add_le_add ((w.g_upper hy).trans (min_le_left _ _)) hu.2)
      (by positivity)
  unfold Jt
  linarith only [hc,mul_le_mul_of_nonneg_left hi hy.1,mul_le_mul_of_nonneg_left hz hy.1]

end PositionBarrier
end PeriodicFronts
