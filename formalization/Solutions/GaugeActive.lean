module
public import Solutions.GaugeCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform ordinary jet bounds on the interval of observation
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


def unitC (k : ℝ) := 2+1/k+3/k^2

theorem unitC_pos (hk : 0 < k) : 0 < unitC k := by unfold unitC; positivity

theorem unweight (hk : 0 < k) (hg : Mix.Smooth g) (hx : x ∈ openLevels) (hb : k ≤ B x)
    (h₁ : |Mix.dx g x| ≤ M) (h₂ : |Mix.dxx g x| ≤ M) :
    |deriv g x| ≤ M/k ∧ |deriv (deriv g) x| ≤ 3*M/k^2 := by
  constructor
  · rw [le_div_iff₀ hk,mul_comm]
    rw [Mix.dx,abs_mul,abs_of_pos (B_pos hx)] at h₁
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans h₁
  have he : |2*x*Mix.dx g x| ≤ 2*M := by
    rw [mul_assoc,abs_mul,abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (Mix.abs_unit_mul (Mix.abs_level hx) h₁) two_pos.le
  have hv := (abs_add_le _ _).trans (add_le_add h₂ he)
  rw [Mix.dxx_eq hg hx,sub_add_cancel,abs_mul,abs_of_nonneg (sq_nonneg _)] at hv
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hb 2) (abs_nonneg _)).trans
    (hv.trans_eq (by ring))

theorem strip_unit (hk : 0 < k) (hg : Mix.Smooth (P.G t)) (hp : P.Jets 1 t)
    (hx : x ∈ openLevels) (hb : k ≤ B x) : Local (strip (P.G t)) x (unitC k) := by
  have hu (y) (hy : y ∈ openLevels) : |P.G t y| ≤ 1 := by
    refine (hp.mass y hy).trans ?_
    rw [one_mul]
    exact Real.sqrt_le_one.mpr (B_le_one _)
  have h₀ := hu 0 (levels_open zero_level)
  obtain ⟨h₁,h₂⟩ := unweight hk hg hx hb (hp.first x hx) (hp.second x hx)
  have hl := one_div_pos.mpr hk
  have hr : 0 < 3/k^2 := by positivity
  unfold unitC
  constructor
  · refine (abs_sub _ _).trans ?_
    rw [mul_comm (P.G t 0)]
    linarith only [hu x hx,Mix.abs_unit_mul (Mix.abs_B hx) h₀,hl,hr]
  · rw [strip_first hg hx,mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [h₁,Mix.abs_unit_mul (Mix.abs_level hx) h₀,hr]
  rw [strip_second hg hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul 2,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith only [h₂,h₀,hl]

namespace Sample
variable {A₀ : Sample d}

def shape (A : Sample d) (t : ℝ) := strip (A.variation.G t)

def Active (A : Sample d) (k M : ℝ) : Prop :=
  ∀ t ≤ A.cutoff, ∀ x ∈ levels, k ≤ B x → Local (A.shape t) x M

theorem Valid.active (h : A₀.Valid W k K) : A₀.Active k (unitC k) :=
  fun t ht _ hx hb => strip_unit h.pos (h.regular_space t) (h.unit t ht) (levels_open hx) hb

theorem Valid.shape_smooth (h : A₀.Valid W k K) (t : ℝ) : Mix.Smooth (A₀.shape t) :=
  strip_smooth (h.regular_space t)

end Sample


end Gauge

end PastFlow

end Attract

end PeriodicFronts
