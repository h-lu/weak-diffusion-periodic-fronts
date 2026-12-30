module
public import Solutions.GaugeArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smooth centered profiles, their Green densities and integrability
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


def potential (f : ℝ → ℝ) (x : ℝ) := f x / B x
def density (f : ℝ → ℝ) (x : ℝ) := -(1/2)*deriv (deriv f) x
def prior (f : ℝ → ℝ) (x : ℝ) := -(1/2)*deriv f x

structure Slice (f : ℝ → ℝ) (C : ℝ) : Prop extends Weighted f C where
  pos : 0 < C
  smooth : Mix.Smooth f
  even : Twin.EvenOn f
  zero : f 0 = 0

theorem scaled_size (hC : 0 ≤ C) (hx : x ∈ levels)
    (hu : |u| ≤ C*Barrier.cap weight x) : |u/B x| ≤ C*Green.size x := by
  have hb := B_pos (levels_open hx)
  have he : Barrier.cap weight x = B x^(-(1:ℝ)/4)*B x := by
    rw [Barrier.cap,← Real.rpow_add_one hb.ne']
    norm_num [weight]
  rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
  apply hu.trans
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2) (Green.B_lower hx)
      (by norm_num : -(1:ℝ)/4 ≤ 0)) hC) hb.le

theorem potential_smooth (hg : Mix.Smooth g) : Mix.Smooth (potential g) :=
  hg.div Mix.B_smooth fun _ hx => (B_pos hx).ne'

namespace Slice
variable (h : Slice f C)
include h

theorem growth : Twin.Growth (potential f) C :=
  ⟨(potential_smooth h.smooth).continuousOn.mono levels_open,
    fun x hx => scaled_size h.pos.le hx (h.value x (levels_open hx))⟩

theorem gradient (hx : x ∈ levels) : |deriv f x| ≤ C*Green.size x := by
  have hh := scaled_size h.pos.le hx (h.first x (levels_open hx))
  rwa [Mix.dx,mul_div_cancel_left₀ _ (B_pos (levels_open hx)).ne'] at hh

theorem density_bound (hx : x ∈ levels) :
    |density f x| ≤ 3*C*B x^(-(5:ℝ)/4) := by
  rw [density,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
    (h.point h.smooth (levels_open hx))

theorem source : Green.Source (density f) (3*C) := by
  have hc := h.pos
  refine ⟨by positivity,?_,fun _ hx => h.density_bound hx⟩
  have hd : Mix.Smooth (density f) :=
    contDiffOn_const.mul (Mix.diff_smooth (Mix.diff_smooth h.smooth))
  refine Green.integrable_by_square (C := 3*C)
    ((continuousOn_const.sub continuousOn_id).mul (hd.continuousOn.mono levels_open))
    (fun x hx => ?_)
  rw [abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
  have hm : |density f x| ≤ Green.major (3*C) x :=
    (h.density_bound hx).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2) (Green.B_lower hx) (by norm_num)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx.2.le)).trans ?_
  rw [Green.size_major hx]
  exact mul_le_mul_of_nonneg_left (Green.size_le_square hx) (by positivity)

end Slice


end Gauge

end PastFlow

end Attract

end PeriodicFronts
