module
public import Solutions.TrialPrimitiveTail
public import Solutions.PassFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform first derivative inherited by the actual limiting centered slope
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

theorem density_rate {U : ℝ → ℝ} (hu : Mix.Smooth U) (hx : x ∈ openLevels) :
    Mix.dx (Mix.density U) x = B x * ((-2*x)*U x+B x*deriv U x) := by
  unfold Mix.dx Mix.density
  rw [((B_deriv x).fun_mul (Mix.diff hu hx)).deriv]

theorem density_limit (h : SampleLimit A W k M G) (t : ℝ) (hx : x ∈ openLevels) :
    Tendsto (fun i => Mix.dx (Mix.density (A.deviation i t)) x) atTop
      (𝓝 (Mix.dx (Mix.density (G t).u) x)) := by
  have hd := h.smooth.point hx t 1
  have hv := h.smooth.point hx t 0
  simp only [iteratedDeriv_one] at hd
  simp only [iteratedDeriv_zero] at hv
  simp only [density_rate (h.smooth.seq _ _) hx,density_rate (h.smooth.smooth _) hx]
  exact ((hv.const_mul _).add (hd.const_mul _)).const_mul _

theorem first_uniform (h : SampleLimit A W k M G) (hl : floorS d < sLow) :
    ∃ C, 0 < C ∧ ∀ t, ∀ x ∈ openLevels, |Mix.dx (Mix.density (G t).u) x| ≤ C := by
  obtain ⟨_,_,D,_,_,hc,hd⟩ := spatial_goal d hl W
  refine ⟨D 1,hc 1,fun t x hx => le_of_tendsto (density_limit h t hx).abs ?_⟩
  filter_upwards [hd.along h.legal.1] with i hi
  have ho := (h.legal.2 i)
  apply Passage.stretched_first (h.legal.1.1 i).1 (h.smooth.seq i t) _ hx
  intro τ ξ
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hi _ ho.1 _ _ ho.2).2 1 τ ξ)

theorem slope_abs_bound (hr : Readout d k M f) (hx : x ∈ levels) :
    |B x * f.u x| ≤ M := by
  have h := hr.read _ low_band
  have he := h.slope x hx
  rw [mul_add] at he
  have hp := mul_nonneg (B_pos (levels_open hx)).le h.radius.1
  have hu := (mul_le_of_le_one_left h.radius.1 (B_le_one x)).trans h.radius.2
  exact abs_le.mpr ⟨by linarith only [hu,he.1,h.pos],by linarith only [he.2,hp]⟩

theorem first_slope (hr : Readout d k M f) (hx : x ∈ levels)
    (hc : |Mix.dx (Mix.density f.u) x| ≤ C) :
    |B x^2 * deriv f.u x| ≤ C + 2*M := by
  have he : B x^2 * deriv f.u x = Mix.dx (Mix.density f.u) x + 2*x*(B x*f.u x) := by
    rw [density_rate hr.regular.smooth (levels_open hx)]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  refine add_le_add hc ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le hx.1)]
  exact mul_le_mul (mul_le_of_le_one_right two_pos.le hx.2.le) (slope_abs_bound hr hx)
    (abs_nonneg _) two_pos.le

theorem slope_uniform (h : SampleLimit A W k M G) (hl : floorS d < sLow) :
    ∃ C, 0 < C ∧ ∀ t, ∀ x ∈ levels, |B x^2 * deriv (G t).u x| ≤ C := by
  obtain ⟨C,hc,he⟩ := first_uniform h hl
  have hp := ((h.readout 0).read _ low_band).M_pos
  exact ⟨C+2*M,by positivity,fun t _ hx => first_slope (h.readout t) hx
    (he t _ (levels_open hx))⟩

end TrialFlow

end PeriodicFronts
