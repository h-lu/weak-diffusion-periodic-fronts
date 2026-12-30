module
public import Solutions.GaugePush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform estimate for the derivative of the observed variation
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


def readingC (k L M : ℝ) := driverC k L*(1+M)+7+rateC k L*M*20

namespace Estimated
variable (h : A₀.Estimated W k K L M)
include h

theorem drift_bound (ht : t ≤ A₀.cutoff) : |A₀.drift t| ≤ driverC k L*(1+M)+7 := by
  have hz := (h.read₁ t).data
  have hv := h.local_bound t ht _ hz.level hz.cut
  have he := driven_error h.toReference h.grad h.grad_pos (P := A₀.variation)
    (h.regular_space t) hv
  let b := 7*B (A₀.H.P.z t)*A₀.variation.e t
  have hb : |b| ≤ 7 := by
    unfold b
    rw [abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<7)
      (B_pos (h.level t)))]
    exact (mul_le_of_le_one_right (by have := B_pos (h.level t); positivity)
      (h.unit _ ht).field).trans (mul_le_of_le_one_right (by norm_num) (B_le_one _))
  have hu := he.trans (mul_le_mul_of_nonneg_left (add_le_add (h.observed ht) le_rfl) h.positive.le)
  have hw := (abs_add_le (A₀.drift t-b) b).trans (add_le_add hu hb)
  rwa [sub_add_cancel] at hw

theorem reading_bound (ht : t ≤ A₀.cutoff) : |A₀.reading t| ≤ readingC k L M := by
  apply (abs_add_le _ _).trans
  refine add_le_add (h.drift_bound ht) ?_
  rw [abs_mul]
  exact mul_le_mul (h.rate_le ht) (h.vel₁_bound t) (abs_nonneg _)
    ((abs_nonneg _).trans (h.rate_le ht))

theorem reading_int (l : ℝ) (hr : r ≤ A₀.cutoff) : IntegrableOn A₀.reading (Icc l r) :=
  h.integrable _ _ (fun _ ht => h.reading_cont ht)
    (fun _ ht => h.reading_bound (ht.2.trans hr))

end Estimated

end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
