module
public import Solutions.RadialWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the divided primitive uniform in diffusion time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

theorem relax (h : Readout d k M f) (hK : 0 < K) (hle : K ≤ k) (hN : M ≤ N) :
    Readout d K N f := by
  refine ⟨h.regular,fun s hs => ?_⟩
  have hr := h.read s hs
  exact ⟨hK,⟨hr.radius.1,hr.radius.2.trans hN⟩,hr.level,hle.trans hr.cut,
    fun x hx => ⟨hle.trans (hr.slope x hx).1,(hr.slope x hx).2.trans hN⟩,
    hr.tail,hr.crossing,hr.observation⟩

theorem shared (hf : Readout d k M f) {a b : ℝ} (hg : ∀ t, Readout d a b (G t)) :
    ∃ K N : ℝ, Readout d K N f ∧ ∀ t, Readout d K N (G t) := by
  have hp := lt_min (hf.read _ low_band).pos ((hg 0).read _ low_band).pos
  exact ⟨min k a,max M b,relax hf hp (min_le_left _ _) (le_max_left _ _),
    fun t => relax (hg t) hp (min_le_right _ _) (le_max_right _ _)⟩

variable (h : Readout d k M f)
include h

theorem k_one : k ≤ 1 := (h.read _ low_band).cut.trans (B_le_one _)

theorem abs_slope (hy : y ∈ levels) : |f.u y| ≤ M * (1 / B y) := by
  have hr := h.read _ low_band
  have hb := B_pos (levels_open hy)
  rw [← mul_div_assoc,mul_one,abs_le]
  have hl : 0 < f.u y+f.r sLow := hr.pos.trans_le (hr.lower hy)
  refine ⟨?_,(le_div_iff₀ hb).mpr ?_⟩
  · have hu : M ≤ M/B y := (le_div_iff₀ hb).mpr
      (mul_le_of_le_one_right hr.M_pos.le (B_le_one y))
    linarith only [hu,hr.radius.2,hl]
  linarith only [(hr.slope y hy).2,mul_nonneg hb.le hr.radius.1]

theorem primitive_bound (hy : y ∈ levels) : y * |radial f y| ≤ M * distance y := by
  have hi := (level_integral B_inverse_smooth.continuousOn (levels_open hy)).const_mul M
  rw [show y * |radial f y| = |y * radial f y| by rw [abs_mul,abs_of_nonneg hy.1],
    ← primitive_eq,distance,anchored,anchored,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hy.1).trans
    (intervalIntegral.integral_mono_on hy.1
      (level_integral h.regular.smooth.continuousOn (levels_open hy)).abs hi ?_)
  exact fun _ hx => abs_slope h ⟨hx.1,hx.2.trans_lt hy.2⟩

theorem radial_local (hy : y ∈ levels) : |radial f y| ≤ M/B y := by
  rcases hy.1.eq_or_lt with h0|h0
  · rw [← h0,radial_zero]
    simpa [div_eq_mul_inv] using abs_slope h zero_level
  apply le_of_mul_le_mul_left _ h0
  have he := distance_difference zero_level hy hy.1
  rw [distance_zero,sub_zero,sub_zero] at he
  exact (primitive_bound h hy).trans
    ((mul_le_mul_of_nonneg_left he (h.read _ low_band).M_pos.le).trans_eq (by ring))

theorem radial_growth (hy : y ∈ levels) : |radial f y| ≤ 2*M*(1+distance y) := by
  have hm := (h.read _ low_band).M_pos
  have hd := distance_nonneg hy
  rcases le_total y (1/2) with hh|hh
  · have hl : 1/2 ≤ B y := by linarith only [hh,Green.B_lower hy]
    refine (radial_local h hy).trans ?_
    have he := (div_le_iff₀ (B_pos (levels_open hy))).mpr
      (show M ≤ 2*M*B y by linarith only [mul_le_mul_of_nonneg_left hl hm.le])
    linarith only [he,mul_nonneg hm.le hd]
  linarith only [primitive_bound h hy,hm,mul_le_mul_of_nonneg_right hh (abs_nonneg (radial f y))]

end Radial

end PeriodicFronts
