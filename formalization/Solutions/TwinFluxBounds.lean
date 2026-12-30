module
public import Solutions.TwinMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Flux bounds for the diffusion and pressure terms of the source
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

namespace Flux

theorem scale (hg : Flux L g) (r : ℝ) : Flux (|r| * L) (fun x => r*g x) := by
  refine ⟨contDiffOn_const.mul hg.smooth,fun x hx => by rw [hg.even x hx],?_,?_,?_⟩
  · intro x hx
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.value x hx) (abs_nonneg _)
  · intro x hx
    rw [deriv_const_mul_field,abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.first x hx) (abs_nonneg _)
  intro x hx
  rw [deriv_const_mul_field',deriv_const_mul_field,mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (hg.second x hx) (abs_nonneg _)

theorem sub (hf : Flux M f) (hg : Flux L g) : Flux (M+L) (fun x => f x-g x) := by
  refine ⟨hf.smooth.sub hg.smooth,fun x hx => by rw [hf.even x hx,hg.even x hx],?_,?_,?_⟩
  · intro x hx
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.value x hx) (hg.value x hx))
  · intro x hx
    rw [((Mix.diff hf.smooth (levels_open hx)).fun_sub (Mix.diff hg.smooth (levels_open hx))).deriv]
    exact (abs_sub _ _).trans (add_le_add (hf.first x hx) (hg.first x hx))
  intro x hx
  have he : deriv (fun y => f y-g y) =ᶠ[𝓝 x] fun y => deriv f y-deriv g y := by
    filter_upwards [isOpen_Ioo.mem_nhds (levels_open hx)] with y hy
    exact ((Mix.diff hf.smooth hy).fun_sub (Mix.diff hg.smooth hy)).deriv
  rw [he.deriv_eq,((Mix.twice hf.smooth (levels_open hx)).fun_sub
    (Mix.twice hg.smooth (levels_open hx))).deriv,mul_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.second x hx) (hg.second x hx))

variable (hf : Mix.Coeff k L f) (hk : 0 < k) (hL : 0 < L) (he : EvenOn f)
include hf hk hL he

theorem pressure : Flux (5*L) (fun y => B y*f y) := by
  refine ⟨Mix.B_smooth.mul hf.smooth,fun y hy => by rw [he y hy]; simp [B],?_,?_,?_⟩
  · intro y hy
    have hh := levels_open hy
    rw [mul_comm,abs_mul,abs_of_pos (B_pos hh)]
    exact mul_le_mul_of_nonneg_right ((hf.abs_value hk hh).trans
      (by linarith only [hL])) (B_pos hh).le
  · intro y hy
    have hh := levels_open hy
    rw [Mix.product_first hf.smooth hh]
    exact (hf.drift_le hk hh).trans (by linarith only [hL])
  intro y hy
  have hh := levels_open hy
  rw [Mix.product_second hf.smooth hh,sub_right_comm]
  exact hf.reaction_le hk hh

theorem diffusion : Flux (19*L) (fun y => B y^2*f y) := by
  refine ⟨(Mix.B_smooth.pow 2).mul hf.smooth,fun y hy => by rw [he y hy]; simp [B],?_,?_,?_⟩
  · intro y hy
    have hh := levels_open hy
    rw [sq,mul_assoc,mul_comm,abs_mul,abs_of_pos (B_pos hh)]
    exact mul_le_mul_of_nonneg_right ((Mix.abs_unit_mul (Mix.abs_B hh)
      (hf.abs_value hk hh)).trans (by linarith only [hL])) (B_pos hh).le
  · intro y hy
    have hh := levels_open hy
    have hu := ((B_deriv y).fun_mul (Mix.diff (Mix.B_smooth.mul hf.smooth) hh)).deriv
    rw [Mix.product_first hf.smooth hh] at hu
    rw [show (fun x => B x^2*f x) = (fun x => B x*(B x*f x)) by
      ext x; rw [sq,mul_assoc],hu]
    apply (abs_add_le _ _).trans
    rw [show -2*y*(B y*f y) = -2*(y*(B y*f y)) by ring,abs_mul (-2:ℝ),
      abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₁ := Mix.abs_unit_mul (Mix.abs_B hh) (hf.drift_le hk hh)
    unfold Mix.drift at h₁
    linarith only [Mix.abs_unit_mul (Mix.abs_level hh)
      (Mix.abs_unit_mul (Mix.abs_B hh) (hf.abs_value hk hh)),
      h₁,hL]
  intro y hy
  exact Mix.abs_unit_mul (Mix.abs_B (levels_open hy)) (hf.second_le hk (levels_open hy))

end Flux

end Twin

end PeriodicFronts
