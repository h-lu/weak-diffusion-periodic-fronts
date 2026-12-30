module
public import Solutions.GaugeSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Returning from the weighted coordinate to physical levels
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


open Barrier

structure Weighted (g : ℝ → ℝ) (C : ℝ) : Prop where
  value : ∀ x ∈ openLevels, |g x| ≤ C*cap weight x
  first : ∀ x ∈ openLevels, |Mix.dx g x| ≤ C*cap weight x
  second : ∀ x ∈ openLevels, |Mix.dxx g x| ≤ C*cap weight x

theorem remove_weight (hx : x ∈ openLevels) (hu : |Mix.power weight x*u| ≤ C) :
    |u| ≤ C*cap weight x := by
  rw [abs_mul,abs_of_pos (Mix.power_pos weight hx),Mix.power,Real.rpow_neg (B_pos hx).le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos (B_pos hx) _),mul_comm] at hu
  exact hu

theorem product_estimate (hx : x ∈ openLevels) (hu : |Mix.power weight x*u| ≤ C) :
    |Mix.dx (Mix.power weight) x*u| ≤ 2*C ∧
    |Mix.dxx (Mix.power weight) x*u| ≤ 6*C := by
  have hw := Ioo_subset_Icc_self weight_mem
  have hb := B_pos hx
  have hp := Mix.power_pos weight hx
  have hd : 0 ≤ Mix.dxx (Mix.power weight) x := by
    rw [Mix.dxx_power _ hx]
    have := weight_mem.1
    positivity
  rw [abs_mul,abs_of_pos hp] at hu
  rw [abs_mul,abs_mul (Mix.dxx _ _),abs_of_nonneg hd]
  constructor
  · apply (mul_le_mul_of_nonneg_right (Mix.dx_power_le hw hx) (abs_nonneg u)).trans
    linarith only [hu]
  apply (mul_le_mul_of_nonneg_right (Mix.dxx_power_le hw hx) (abs_nonneg u)).trans
  linarith only [hu]

theorem unwarp (hg : Mix.Smooth g) (hu : Sample.Three (Zoom.warp weight g) C) :
    Weighted g (19*C) := by
  have hc := (abs_nonneg _).trans (hu 0).1
  have hb (x : ℝ) (hx : x ∈ openLevels) :
      |Mix.power weight x*g x| ≤ C ∧ |Mix.power weight x*Mix.dx g x| ≤ 3*C ∧
        |Mix.power weight x*Mix.dxx g x| ≤ 19*C := by
    obtain ⟨h₀,h₁,h₂⟩ := hu (artanh x)
    rw [Zoom.warp,tanh_artanh hx] at h₀
    rw [Zoom.first hg,tanh_artanh hx] at h₁
    rw [Zoom.second hg,tanh_artanh hx] at h₂
    obtain ⟨ha,hb⟩ := product_estimate hx h₀
    have he : |Mix.power weight x*Mix.dx g x| ≤ 3*C := by
      have hh := (abs_sub _ _).trans (add_le_add h₁ ha)
      rw [add_sub_cancel_left] at hh
      exact hh.trans_eq (by ring)
    have hf := (product_estimate hx he).1
    have hf' : |2*Mix.dx (Mix.power weight) x*Mix.dx g x| ≤ 2*(2*(3*C)) := by
      rw [mul_assoc,abs_mul,abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hf two_pos.le
    have hv := (abs_sub _ _).trans (add_le_add h₂ ((abs_add_le _ _).trans (add_le_add hb hf')))
    rw [add_sub_cancel_left] at hv
    exact ⟨h₀,he,hv.trans_eq (by ring)⟩
  exact ⟨fun x hx => remove_weight hx ((hb x hx).1.trans (by linarith only [hc])),
    fun x hx => remove_weight hx ((hb x hx).2.1.trans (by linarith only [hc])),
    fun x hx => remove_weight hx (hb x hx).2.2⟩


end Gauge

end PastFlow

end Attract

end PeriodicFronts
