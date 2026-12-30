module
public import Solutions.GaugePotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The endpoint term vanishes and the Green representation is exact
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

namespace Slice
variable (h : Slice f C)
include h


theorem endpoint : Tendsto f (𝓝[<] 1) (𝓝 0) := by
  have hb : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    simpa only [B,one_pow,sub_self] using
      ((B_cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  have ht := hb.sqrt.const_mul C
  rw [sqrt_zero,mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
  rw [Real.norm_eq_abs]
  exact (h.value _ (levels_open hx)).trans
    (mul_le_mul_of_nonneg_left (Barrier.outer (levels_open hx)) h.pos.le)

theorem flat_end : Tendsto (fun x => (1-x)*deriv f x) (𝓝[<] 1) (𝓝 0) :=
  Green.vanish_by_square (C := C) fun _ hx =>
    (h.gradient hx).trans (mul_le_mul_of_nonneg_left (Green.size_le_square hx) h.pos.le)

theorem prior_eq (hx : x ∈ levels) : Green.prior (density f) x = prior f x := by
  have hd (y) (hy : y ∈ openLevels) : HasDerivAt (prior f) (density f y) y :=
    (Mix.twice h.smooth hy).const_mul _
  have hi := (intervalIntegrable_iff_integrableOn_Ico_of_le hx.1).mpr (h.source.integrable_before hx)
  rw [Green.prior,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ hy => hd _ (level_segment (levels_open hx) hy)) hi]
  have he : prior f 0 = 0 := by
    rw [prior,Mix.even_deriv h.smooth (fun _ hy => h.even _ (levels_open hy)),mul_zero]
  rw [he,sub_zero]

theorem after_eq (hx : x ∈ levels) :
    Green.after (density f) x = ((1-x)*deriv f x+f x)/2 := by
  let H := fun y => -(1/2)*((1-y)*deriv f y+f y)
  have hd (y) (hy : y ∈ levels) : HasDerivAt H ((1-y)*density f y) y := by
    have hz := levels_open hy
    refine (((((hasDerivAt_id' y).const_sub 1).fun_mul (Mix.twice h.smooth hz)).fun_add
      (Mix.diff h.smooth hz)).const_mul (-(1/2))).congr_deriv ?_
    unfold density
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ico_of_le hx.2.le).mpr
    (h.source.integrable_after hx)
  have ht : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (h.flat_end.add h.endpoint).const_mul (-(1/2))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx.2
    (fun y hy => hd y ⟨hx.1.trans hy.1.le,hy.2⟩) hi
    ((hd _ hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  rw [Green.after,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.2.le,hh]
  unfold H
  ring

theorem green : Green.Slice (potential f) (density f) (3*C) := by
  refine ⟨h.source,fun _ hx => (potential_smooth h.smooth).contDiffAt
    (isOpen_Ioo.mem_nhds (levels_open hx)),fun x hx => ?_⟩
  rw [h.source.representation hx,Green.value,h.prior_eq hx,h.after_eq hx,prior,potential]
  ring


end Slice

end Gauge

end PastFlow

end Attract

end PeriodicFronts
