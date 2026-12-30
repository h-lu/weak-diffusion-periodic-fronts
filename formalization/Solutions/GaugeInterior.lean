module
public import Solutions.GaugePolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform vanishing of the observation and decay at interior times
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

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}

namespace UniformBatch
variable (h : UniformBatch A W k K L C)
include h

open Sample (factor)

theorem observation_small : Tendsto
    (fun i => 2*factor k (driverC k L) (A i).η*unitC k) atTop (𝓝 0) := by
  have ht := (((sq_zero.comp h.approach.tendsto).const_mul
    (nextC (k/2) (driverC k L))).const_mul 2).mul_const (unitC k)
  rw [mul_zero,mul_zero,zero_mul] at ht
  exact ht

theorem obs_zero (ht : Past A T) :
    Tendsto (fun i => (A i).obs (T i)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _)
    (fun i => (h.est i).observation (ht i)) h.observation_small

theorem elapsed_zero :
    Tendsto (fun i => fieldLoss (k/2) W.long (4*sizeX (k/2) (driverC k L)*unitC k)
      (2*timeC (k/2) (driverC k L)*unitC k) (2*factor k (driverC k L) (A i).η*unitC k) (A i).η) atTop (𝓝 0) := by
  have ha := h.approach.2.2
  have h₁ := (ha.const_mul 5).mul_const (4*sizeX (k/2) (driverC k L)*unitC k)
  have h₂ := h.observation_small.const_mul W.long
  have h₃ := (ha.const_mul (12000/(k/2)+100*W.long)).const_mul (2*timeC (k/2) (driverC k L)*unitC k)
  simpa only [fieldLoss,mul_zero,zero_mul,zero_add] using (h₁.add h₂).add h₃

theorem interior_field (hj : ∀ i, N i < 2*(A i).last) (hδ : 0 < δ)
    (ht : ∀ i, U i ∈ Icc ((A i).H.P.hit (N i)+δ) ((A i).H.P.hit (N i+1))) :
    Tendsto (fun i => (A i).variation.e (U i)) atTop (𝓝 0) := by
  have hh := h.elapsed_zero.div_const δ
  rw [zero_div] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) hh
  have hl : δ ≤ U i-(A i).H.P.hit (N i) := by linarith only [(ht i).1]
  have hu := (h.est i).decay (hj i) (t := U i)
    ⟨sub_nonneg.mp (hδ.le.trans hl),(ht i).2⟩
  rw [abs_mul,abs_of_pos (hδ.trans_le hl)] at hu
  rw [le_div_iff₀ hδ,mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hu

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
