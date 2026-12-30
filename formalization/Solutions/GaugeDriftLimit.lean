module
public import Solutions.GaugeOffsetLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Limit of the moving observation before the clock correction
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


variable (hs : Station d F) (hv : s ∈ band)
  (ht : Tendsto ((diagonal A).sensed U) atTop (𝓝 s))
include hs hv ht
variable (he : Tendsto ((diagonal A).charge U) atTop (𝓝 a))
include he

theorem level_velocity :
    Tendsto (fun i => deriv (A i).H.P.z (U i)) atTop
      (𝓝 (-(1/F.vel s (F.z s))*(F.z s*PeriodicFronts.F a))) := by
  have hz := h.crossing hs hv ht
  have hp := h.pressure_limit hs hv ht (hs.valid.level hv) hz
  have hd := small_mul_bounded (v := fun i =>
    deriv (inverseSlope (A i).H.P.Q (U i)) ((A i).H.P.z (U i))) h.approach.2.1
    (Eventually.of_forall fun i =>
      pressure_gradient (h.valid i).toReference (h.est i).grad _ ((h.valid i).level _))
  have hr := hp.neg.mul ((hz.mul (he.const_mul 7)).sub hd)
  rw [sub_zero] at hr
  refine hr.congr fun i => ?_
  rw [(h.valid i).level_rate,mul_comm _ (A i).ε]
  rfl

theorem drift_limit (hh : Snapshot A U f)
    (hx : Tendsto (fun i => (A i).variation.e (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A i).drift (U i)) atTop
      (𝓝 (geomDiff F (prior f) s*PeriodicFronts.F a)) := by
  have hz := h.crossing hs hv ht
  have hp := h.pressure_limit hs hv ht (hs.valid.level hv) hz
  have hm := h.approach.2.1.mul (hp.pow 2)
  rw [zero_mul] at hm
  have h₁ := small_mul_bounded (v := fun i =>
      deriv (deriv ((A i).variation.G (U i))) ((A i).H.P.z (U i))) hm
    (Eventually.of_forall fun i => (h.est i).variation_second (hh.past i)
      ((h.valid i).read₁ (U i)).data.level ((h.valid i).read₁ (U i)).data.cut)
  have h₂ := (hx.const_mul 7).mul ((B_cont.tendsto _).comp hz)
  have h₃ := (h.derivative_limit hs hv ht hh).mul (h.level_velocity hs hv ht he)
  have hu := (h₁.add h₂).add h₃
  rw [mul_zero,zero_mul,zero_add,zero_add,show
    (deriv f (F.z s) - 2*F.z s*(-traceValue F (prior f) s)) *
      (-(1/F.vel s (F.z s))*(F.z s*PeriodicFronts.F a)) =
    geomDiff F (prior f) s*PeriodicFronts.F a by unfold geomDiff crossDiff prior; ring] at hu
  refine hu.congr fun i => ?_
  rw [mul_comm (deriv (deriv ((A i).variation.G (U i))) _)]
  rfl

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
