module
public import Solutions.GaugeBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform landing estimates up to the change of clock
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

namespace LinearLeg
variable {X Z V R : ℝ → ℝ} {i N : ℝ} (h : LinearLeg m C M η ρ I a b c X Z V R)
include h


theorem x_early (ht : t ∈ Icc I.start a) : |X t| ≤ sizeX m C*full I Z a M := by
  have hp := h.path.pos
  refine stay_abs ht.1 h.cx.continuousOn ?_ ?_
  · rw [h.start,abs_zero]
    exact mul_nonneg (sizeX_pos hp h.const_pos).le h.full_nn
  intro s hts hx
  have hi : s ∈ Ioo I.start a := ⟨hts.1,hts.2.trans_le ht.2⟩
  have hj := Ioo_subset_Icc_self hi
  have hz := (le_add_of_nonneg_right h.error_nn).trans (h.z_early hj)
  exact ⟨_,h.dx hi,(h.balance (Ioo_subset_Ioc_self hi)).damping hp h.path.small h.const_pos
    h.full_nn h.path.relax h.cond.tiny hx hz (h.path.d_range hj).1 (h.path.h_upper hj)⟩

theorem rate_early (ht : t ∈ Ioc I.start a) : |R t| ≤ sizeRate m C*full I Z a M :=
  (h.balance ht).bound h.path.pos (h.x_early (Ioc_subset_Icc_self ht))

theorem late_error (ht : t ∈ Ioo I.start a) (hl : 1/2 ≤ I.phase a t) (hi : |i| = 1) :
    |i*R t*I.h t| ≤ 600*sizeRate m C*η*full I Z a M := by
  have hh := h.path.late_phase (Ioo_subset_Icc_self ht) hl
  have hu := h.rate_early (Ioo_subset_Ioc_self ht)
  rw [abs_mul,abs_mul,hi,one_mul]
  apply (mul_le_mul hu hh (abs_nonneg _) ((abs_nonneg _).trans hu)).trans
  exact le_of_eq (by ring)


end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts
