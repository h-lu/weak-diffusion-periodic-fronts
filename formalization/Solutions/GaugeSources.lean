module
public import Solutions.GaugeMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The three source coefficients scale with the active jet bound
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

namespace Sample
variable {A₀ : Sample d}


def forcingC (k L : ℝ) := (1/k)^2*(1+2*originC k)+2*rateC k L*(1/k)
def sourceC (k L : ℝ) := forcingC k L + 2*originC k + 2*rateC k L

theorem forcingC_pos (hk : 0 < k) (hL : 0 < L) : 0 < forcingC k L := by
  have := originC_pos hk
  have := rateC_pos hk hL
  unfold forcingC
  positivity

theorem sourceC_pos (hk : 0 < k) (hL : 0 < L) : 0 < sourceC k L := by
  have := originC_pos hk
  have := rateC_pos hk hL
  have := forcingC_pos hk hL
  unfold sourceC
  positivity

theorem Valid.pressure_range (h : A₀.Valid W k K) (t : ℝ) (hx : x ∈ openLevels) :
    A₀.pressure t x ∈ Icc (B x/K) (B x/k) := view_pressure (h.read₁ t) hx

theorem Valid.pressure_pos (h : A₀.Valid W k K) (t : ℝ) (hx : x ∈ openLevels) :
    0 < A₀.pressure t x := (div_pos (B_pos hx) h.big).trans_le (h.pressure_range t hx).1

theorem Valid.pressure_le (h : A₀.Valid W k K) (t : ℝ) (hx : x ∈ openLevels) :
    A₀.pressure t x ≤ 1/k :=
  (h.pressure_range t hx).2.trans (div_le_div_of_nonneg_right (B_le_one _) h.pos.le)

namespace Estimated
variable (h : A₀.Estimated W k K L M)
include h

theorem variation_second (ht : t ≤ A₀.cutoff) (hx : x ∈ levels) (hb : k ≤ B x) :
    |deriv (deriv (A₀.variation.G t)) x| ≤ (1+2*originC k)*M := by
  have hh := (strip_recover (g := A₀.variation.G t) (h.regular_space t) (levels_open hx)
    (h.local_bound t ht _ hx hb) (h.origin ht)).2
  rw [add_mul,one_mul,mul_assoc]
  exact hh

theorem at_center (ht : t ≤ A₀.cutoff) : |A₀.flux t 0| ≤ forcingC k L*M := by
  have hp := h.pressure_pos t (levels_open zero_level)
  have hu := h.pressure_le t (levels_open zero_level)
  have hh := h.variation_second ht zero_level (by simpa [B] using h.upper)
  have hv := mul_le_mul (pow_le_pow_left₀ hp.le hu 2) hh (abs_nonneg _) (sq_nonneg _)
  have hr := mul_le_mul (h.rate_le ht) hu hp.le ((abs_nonneg _).trans (h.rate_le ht))
  rw [flux,forcingC]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (2*_ : ℝ),abs_mul 2,abs_of_nonneg (sq_nonneg _),
    abs_of_pos hp,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith only [hv,hr]

theorem sources (ht : t ≤ A₀.cutoff) :
    |-A₀.flux t 0| ≤ sourceC k L*M ∧ |-2*A₀.offset t| ≤ sourceC k L*M ∧
      |2*A₀.speed t| ≤ sourceC k L*M := by
  have ho := mul_nonneg (originC_pos h.pos).le h.error_nn
  have hr := mul_nonneg (rateC_pos h.pos h.grad_pos).le h.error_nn
  have hf := mul_nonneg (forcingC_pos h.pos h.grad_pos).le h.error_nn
  rw [abs_neg,abs_mul,abs_neg,abs_mul 2,abs_of_pos (two_pos : (0:ℝ)<2),offset,sourceC]
  exact ⟨by linarith only [h.at_center ht,ho,hr],by linarith only [h.origin ht,hf,hr],
    by linarith only [h.rate_le ht,hf,ho]⟩

theorem motion (ht : t ≤ A₀.cutoff) : Zoom.Motion A₀.ε (sourceC k L*M) A₀.H.P.Q A₀.shape t := by
  obtain ⟨h₁,h₂,h₃⟩ := h.sources ht
  refine ⟨h.shape_smooth t,-A₀.flux t 0,-2*A₀.offset t,2*A₀.speed t,h₁,h₂,h₃,fun x hx => ?_⟩
  refine (h.shape_rate t hx).congr_deriv ?_
  rw [h.expand t hx]
  unfold pressure
  ring

end Estimated


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
