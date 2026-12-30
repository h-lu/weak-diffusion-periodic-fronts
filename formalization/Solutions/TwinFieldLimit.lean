module
public import Solutions.TwinElapsed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Vanishing of the normalized electric difference in the interior of every leg
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem elapsed_zero :
    Tendsto (fun i => elapsedC k K W.long (A.η i)) atTop (𝓝 0) := by
  have ha := h₀.approach.2.2
  have h₁ := (ha.const_mul 5).mul_const (fieldC k K)
  have h₂ := h₀.ns_small.const_mul W.long
  have h₃ := (ha.const_mul (12000/(k/2)+100*W.long)).const_mul (demandC k K)
  simpa only [elapsedC,fieldLoss,mul_zero,zero_mul,zero_add] using (h₁.add h₂).add h₃

theorem interior_field (hδ : 0 < δ)
    (ht : ∀ i, U i ∈ Icc ((A.H i).P.hit (N i)+δ) ((A.H i).P.hit (N i+1))) :
    Tendsto (fun i => (A.H i).nE (U i)) atTop (𝓝 0) := by
  have hh := h₀.elapsed_zero.div_const δ
  rw [zero_div] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) hh
  have hl : δ ≤ U i-(A.H i).P.hit (N i) := by linarith only [(ht i).1]
  have hu := (h₀.good i).elapsed (h₀.pos i) (n := N i) (t := U i)
    ⟨sub_nonneg.mp (hδ.le.trans hl),(ht i).2⟩
  rw [abs_mul,abs_of_pos (hδ.trans_le hl)] at hu
  rw [le_div_iff₀ hδ,mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hu

end Family.Valid

end Twin

end PeriodicFronts
