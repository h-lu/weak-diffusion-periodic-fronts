module
public import Solutions.GaugeExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The linear reading stays small through the approach to the fold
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


theorem z_le (ht : t ∈ Icc I.start a) : |Z t|+M ≤ 2*base I Z M :=
  (h.z_early ht).trans h.absorb

theorem x_le (ht : t ∈ Icc I.start a) : |X t| ≤ 2*sizeX m C*base I Z M := by
  apply (h.x_early ht).trans
  linarith only [mul_le_mul_of_nonneg_left h.absorb (sizeX_pos h.path.pos h.const_pos).le]

theorem r_le (ht : t ∈ Ioc I.start a) : |R t| ≤ 2*sizeRate m C*base I Z M := by
  apply (h.rate_early ht).trans
  linarith only [mul_le_mul_of_nonneg_left h.absorb (sizeRate_pos h.path.pos h.const_pos).le]

theorem driver_same (ht : t ∈ Icc a I.stop) : |V t| ≤ C*(|Z t|+M) := by
  obtain ⟨_,_,he⟩ := h.driver _ (Icc_subset_Icc_left h.path.time.1.le ht)
  rwa [h.zero ht,mul_zero,add_zero] at he

theorem b_stop : b < I.stop := h.path.fold_time.2.trans h.path.bridge_time

theorem z_pre (ht : t ∈ Icc a b) : |Z t| ≤ preC m C*I.h t*base I Z M := by
  have hm := h.path.pos
  have hC := h.const_pos
  have hp := h.path.h_pos (Icc_subset_Icc_right h.b_stop.le ht)
  have h₀ := h.exit_bound.trans (pre_start hm hC h.base_nn h.path.relax
    (h.path.approach_size h.cond.scale ht).1)
  have hh : t ≤ I.stop := ht.2.trans h.b_stop.le
  refine stay_abs ht.1 h.cz.continuousOn h₀ ?_
  intro s hs hz
  have hi : s ∈ Ioo a I.stop := ⟨hs.1,hs.2.trans_le hh⟩
  have hj := Ioo_subset_Icc_self hi
  have hc := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
  have hl := h.path.approach_compare h.cond.scale (Ioo_subset_Icc_self hs) ht
  have he := h.path.ascend s ((h.path.pre hc).2.trans fold_bridge.le)
  refine ⟨_,h.dz hi,pre_sign he (h.path.h_pos hj) ?_
    (pre_large hm hC h.error_nn h.err_le hp hl hz.le) (h.driver_same hj)⟩
  linarith only [mul_le_mul_of_nonneg_left (h.path.approach_size h.cond.scale hc).2 hC.le,
    h.cond.approach]

theorem rate_pre (ht : t ∈ Icc a b) (hi : t ∈ Ioc a I.stop) :
    |R t| ≤ preC m C*base I Z M := by
  have hp := h.path.h_pos (Ioc_subset_Icc_self hi)
  rw [h.late hi,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [h.z_pre ht]

theorem z_quadratic (ht : t ∈ Icc a b) :
    |Z t| ≤ 200*preC m C*ρ^2*base I Z M := by
  have hh := (h.path.approach_size h.cond.scale ht).2
  apply (h.z_pre ht).trans
  apply mul_le_mul_of_nonneg_right _ h.base_nn
  linarith only [mul_le_mul_of_nonneg_left hh (preC_pos h.path.pos h.const_pos).le]


end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts
