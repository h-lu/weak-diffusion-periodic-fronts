module
public import Solutions.GaugeNext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds on closed passages including the left clock derivative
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

theorem z_after (ht : t ∈ Icc a I.stop) :
    |Z t| ≤ nextC m C*ρ^2*base I Z M := by
  rcases le_total t b with hl|hl
  · have hC := h.const_pos
    have hm := h.path.pos
    have hh : 200*preC m C ≤ nextC m C := by
      unfold nextC
      linarith only [preC_pos hm hC,afterC_pos hm hC]
    exact (h.z_quadratic ⟨ht.1,hl⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) h.base_nn)
  exact h.z_post ⟨hl,ht.2⟩

theorem z_all (ht : t ∈ Icc I.start I.stop) :
    |Z t|+M ≤ (2+nextC m C)*base I Z M := by
  have hp := (nextC_pos h.path.pos h.const_pos).le
  have hh := mul_nonneg hp h.base_nn
  rcases le_total t a with hl|hl
  · linarith only [h.z_le ⟨ht.1,hl⟩,hh]
  have hs := h.cond.scale.small
  have hd : ρ^2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_right h.cond.scale.pos.le hs).trans hs
  have hu := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hd) h.base_nn
  linarith only [h.z_after ⟨hl,ht.2⟩,hu,h.err_le,h.base_nn]

theorem rate_all (ht : t ∈ Ioc I.start I.stop) :
    |R t| ≤ timeC m C*base I Z M := by
  have hm := h.path.pos
  have hC := h.const_pos
  have hl := sizeRate_pos hm hC
  have he := preC_pos hm hC
  have hu := postC_pos hm hC
  rcases le_or_gt t a with hta|hta
  · apply (h.r_le ⟨ht.1,hta⟩).trans
    exact mul_le_mul_of_nonneg_right (by unfold timeC; linarith only [he,hu]) h.base_nn
  have hi : t ∈ Ioc a I.stop := ⟨hta,ht.2⟩
  rcases le_total t b with hh|hh
  · apply (h.rate_pre ⟨hta.le,hh⟩ hi).trans
    exact mul_le_mul_of_nonneg_right (by unfold timeC; linarith only [hl,hu]) h.base_nn
  apply (h.rate_out ⟨hh,ht.2⟩ hi).trans
  exact mul_le_mul_of_nonneg_right (by unfold timeC; linarith only [hl,he]) h.base_nn

theorem x_all (ht : t ∈ Icc I.start I.stop) : |X t| ≤ 2*sizeX m C*base I Z M := by
  rcases le_total t a with hl|hl
  · exact h.x_le ⟨ht.1,hl⟩
  rw [h.zero ⟨hl,ht.2⟩,abs_zero]
  exact mul_nonneg (mul_pos (by norm_num) (sizeX_pos h.path.pos h.const_pos)).le h.base_nn

theorem z_sharp (ht : t ∈ Icc I.start I.stop) (h₀ : |Z I.start| ≤ N)
    (hn : nextC m C*ρ^2*base I Z M ≤ N) : |Z t| ≤ N := by
  rcases le_total t a with hl|hl
  · have hi : t ∈ Icc I.start a := ⟨ht.1,hl⟩
    rw [h.affine hi]
    exact interpolation_bound h.path.toIncoming hi h₀
      ((h.z_after (left_mem_Icc.mpr h.path.time.2.le)).trans hn)
  exact (h.z_after ⟨hl,ht.2⟩).trans hn


end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts
