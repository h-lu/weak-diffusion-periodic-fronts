module
public import Solutions.GaugeDriver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Estimates for every normalized history with small parameters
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


structure Estimated (A : Sample d) (W : Window) (k K L M : ℝ) : Prop
    extends A.Controlled W k K (driverC k L) M where
  grad : Gradient k K L
  grad_pos : 0 < L
  local_bound : A.Active k M

theorem Valid.estimate (h : A₀.Valid W k K) (hg : Gradient k K L) (hL : 0 < L)
    (he : Effective k (driverC k L) A₀.η) (ha : A₀.Active k M) :
    A₀.Estimated W k K L M := by
  have hc : 0 ≤ M :=
    (abs_nonneg _).trans (ha _ le_rfl _ zero_level (by simpa [B] using h.upper)).value
  exact ⟨⟨h,he,driverC_pos h.pos hL,hc,fun _ hj => h.driven hg hL ha hj⟩,hg,hL,ha⟩

theorem Estimated.refine_bound (h : A₀.Estimated W k K L M) (ha : A₀.Active k C) :
    A₀.Estimated W k K L C :=
  h.estimate h.grad h.grad_pos h.effective ha

theorem eventually_estimated {A : ℕ → Sample d} (h : Batch A W k K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in atTop, (A i).Estimated W k K L (unitC k) := by
  have hp := (h.valid 0).pos
  obtain ⟨L,hL,hg⟩ := Stretched.pressure_gradient hp (h.valid 0).big
  refine ⟨L,hL,?_⟩
  filter_upwards [(effective_ev hp (driverC k L)).along h.approach] with i hi
  exact (h.valid i).estimate hg hL hi (h.valid i).active

def rateC (k L : ℝ) := 2*timeC (k/2) (driverC k L)
def originC (k : ℝ) := 2/k

theorem rateC_pos (hk : 0 < k) (hL : 0 < L) : 0 < rateC k L :=
  mul_pos two_pos (timeC_pos (half_pos hk) (driverC_pos hk hL))

theorem originC_pos (hk : 0 < k) : 0 < originC k := div_pos two_pos hk

namespace Estimated
variable (h : A₀.Estimated W k K L M)
include h

theorem origin (ht : t ≤ A₀.cutoff) : |A₀.variation.G t 0| ≤ originC k*M := by
  have hz := (h.read₁ t).data
  have hh := h.local_bound t ht _ hz.level hz.cut
  refine (strip_origin h.pos hz.cut (g := A₀.variation.G t) hh.value).trans ?_
  rw [originC,div_mul_eq_mul_div,two_mul]
  exact div_le_div_of_nonneg_right (add_le_add (h.obs_le ht) le_rfl) h.pos.le

theorem curvature (ht : t ≤ A₀.cutoff) :
    |deriv (deriv (A₀.shape t)) 0| ≤ M :=
  (h.local_bound t ht _ zero_level (by simpa [B] using h.upper)).second

theorem rate_le (ht : t ≤ A₀.cutoff) : |A₀.speed t| ≤ rateC k L*M := h.clock_bound ht

end Estimated


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
