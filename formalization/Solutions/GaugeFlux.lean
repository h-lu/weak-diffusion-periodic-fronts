module
public import Solutions.GaugeLeftRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint growth of the centered curvature and the pressure flux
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

theorem Weighted.curvature (h : Weighted g C) (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    |B x^2*deriv (deriv g) x| ≤ 3*C*cap weight x := by
  have hh := abs_add_le (Mix.dxx g x) (2*x*Mix.dx g x)
  have he : Mix.dxx g x+2*x*Mix.dx g x = B x^2*deriv (deriv g) x := by
    rw [Mix.dxx_eq hg hx,sub_add_cancel]
  rw [he,mul_assoc 2,abs_mul 2,abs_of_pos (two_pos : (0:ℝ)<2)] at hh
  linarith only [hh,h.second x hx,Mix.abs_unit_mul (Mix.abs_level hx) (h.first x hx)]

theorem Weighted.point (h : Weighted g C) (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    |deriv (deriv g) x| ≤ 3*C*B x^(-(5:ℝ)/4) := by
  have hh := h.curvature hg hx
  have hb := B_pos hx
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  refine hh.trans_eq ?_
  rw [mul_left_comm,cap,← Real.rpow_natCast (B x) 2,← Real.rpow_add hb]
  norm_num [weight]

namespace Sample
variable {A₀ : Sample d}

def fluxC (k L C : ℝ) := (1/k)^2*(3*(C+6*originC k*unitC k)) +
    2*rateC k L*unitC k*(1/k)

theorem fluxC_pos (hk : 0 < k) (hL : 0 < L) (hC : 0 < C) : 0 < fluxC k L C := by
  have := originC_pos hk
  have := unitC_pos hk
  have := rateC_pos hk hL
  unfold fluxC
  positivity

theorem Estimated.flux_le (h : A₀.Estimated W k K L (unitC k)) (ht : t ≤ A₀.cutoff)
    (hw : Weighted (A₀.shape t) C) (hx : x ∈ openLevels) :
    |A₀.flux t x| ≤ fluxC k L C*cap weight x := by
  have hk := h.pos
  have hv := hw.recover (g := A₀.variation.G t) (h.regular_space t) (h.origin ht)
  have hd := hv.curvature (h.regular_space t) hx
  have hp := h.pressure_pos t hx
  have hp' : A₀.pressure t x ≤ 1/k*B x := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (h.pressure_range t hx).2
  have hu := pow_le_pow_left₀ hp.le hp' 2
  rw [mul_pow] at hu
  have he := mul_le_mul_of_nonneg_right hu (abs_nonneg (deriv (deriv (A₀.variation.G t)) x))
  have hh := mul_le_mul_of_nonneg_left hd (sq_nonneg (1/k))
  rw [abs_mul,abs_of_nonneg (sq_nonneg (B x))] at hh
  have hb := hp'.trans (mul_le_mul_of_nonneg_left (inner hx) (one_div_pos.mpr hk).le)
  have hr := mul_le_mul (h.rate_le ht) hb hp.le ((abs_nonneg _).trans (h.rate_le ht))
  rw [flux,fluxC]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (2*_ : ℝ),abs_mul 2,abs_of_nonneg (sq_nonneg _),abs_of_pos hp,
    abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith only [he,hh,hr]

end Sample


end Gauge

end PastFlow

end Attract

end PeriodicFronts
