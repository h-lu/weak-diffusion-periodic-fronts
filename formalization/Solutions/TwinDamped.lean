module
public import Solutions.TwinHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lipschitz control of weighted primitives on the open level interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

def damped (H : Coupling d) (t x : ℝ) := B x^2*H.first t x

theorem power_cancel (hx : x ∈ openLevels) : B x*Mix.power light x ≤ 1 := by
  have hp := B_pos hx
  have hh := Real.rpow_le_rpow_of_exponent_ge hp (B_le_one x)
    (show -(1:ℝ) ≤ -light by norm_num [light])
  rw [Real.rpow_neg hp.le 1,Real.rpow_one,← one_div,le_div_iff₀ hp,mul_comm] at hh
  exact hh

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem first_smooth (t : ℝ) : Mix.Smooth (H.first t) :=
  level_primitive_smooth (h₀.mode_smooth t)

theorem first_deriv (t : ℝ) (hx : x ∈ openLevels) :
    HasDerivAt (H.first t) (H.mode t x) x :=
  level_primitive_deriv (h₀.mode_smooth t).continuousOn hx

theorem cancel_bound (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels) :
    |B x*H.first t x| ≤ 2 ∧ |B x^2*H.mode t x| ≤ 2 := by
  have hp := B_pos hx
  have hh := ((h₀.slice t).1.primitive_growth light_mem hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₀.size_le t)
      (by norm_num : (0:ℝ) ≤ 2)) (Mix.power_pos _ hx).le)
  have hu : B x*(2*H.amp*Mix.power light x) ≤ 2*H.amp := by
    linarith only [mul_le_mul_of_nonneg_left (power_cancel hx) ha.le]
  constructor
  · rw [H.first_eq,← mul_div_assoc,abs_div,abs_of_pos ha,div_le_iff₀ ha,
      abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hh hp.le).trans hu
  rw [mode,← mul_div_assoc,abs_div,abs_of_pos ha,div_le_iff₀ ha,sq,mul_assoc,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (h₀.density t hx) hp.le).trans hu

theorem damped_bound (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels) :
    |H.damped t x| ≤ 2 := by
  rw [damped,sq,mul_assoc]
  exact Mix.abs_unit_mul (Mix.abs_B hx) (h₀.cancel_bound ha t hx).1

theorem damped_deriv (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels) :
    ∃ v : ℝ, HasDerivAt (H.damped t) v x ∧ |v| ≤ 10 := by
  refine ⟨_,((B_deriv x).pow 2).mul (h₀.first_deriv t hx),?_⟩
  obtain ⟨ha,hb⟩ := h₀.cancel_bound ha t hx
  have hh := Mix.abs_unit_mul (Mix.abs_level hx) ha
  norm_num
  rw [show -(2*B x*(2*x)*H.first t x) = -4*(x*(B x*H.first t x)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hh,hb]

theorem damped_rate (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels)
    (hy : y ∈ openLevels) (hxy : x ≤ y) :
    |H.damped t y-H.damped t x| ≤ 10*(y-x) := by
  have hh : Icc x y ⊆ openLevels := Icc_subset_Ioo hx.1 hy.2
  exact abs_rate hxy (fun z hz => (h₀.damped_deriv ha t (hh hz)).choose_spec.1.continuousAt.continuousWithinAt)
    (fun z hz => h₀.damped_deriv ha t (hh (Ioo_subset_Icc_self hz)))

theorem damped_lip (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels)
    (hy : y ∈ openLevels) :
    dist (H.damped t x) (H.damped t y) ≤ 10*dist x y := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₀.damped_rate ha t hy hx h
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
  exact h₀.damped_rate ha t hx hy h

end Good

end Coupling

end Twin

end PeriodicFronts
