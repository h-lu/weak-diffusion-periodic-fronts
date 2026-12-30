module
public import Solutions.GaugePressureLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovery of the offset and the first derivative at the moving crossing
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
variable (hh : Snapshot A U f)
include hh

theorem offset_limit :
    Tendsto (fun i => (A i).offset (U i)) atTop (𝓝 (-traceValue F (prior f) s)) := by
  have hz := h.crossing hs hv ht
  have hx := hs.valid.level hv
  have hb := (B_cont.tendsto _).comp hz
  have hu := ((h.obs_zero hh.past).div hb (B_pos (levels_open hx)).ne').sub
    (hh.height.along (levels_open hx) tendsto_id hz)
  rw [zero_div,zero_sub] at hu
  rw [traceValue,(hh.slice h).profile_eq hx]
  refine hu.congr fun i => ?_
  have hp := B_pos ((h.valid i).level (U i))
  change (A i).obs (U i) / B ((A i).H.P.z (U i)) -
    potential ((A i).shape (U i)) ((A i).H.P.z (U i)) = _
  rw [potential,Sample.shape,strip,Sample.obs,Mode.read,← sub_div,sub_sub_cancel,
    mul_div_cancel_right₀ _ hp.ne']
  rfl

theorem derivative_limit :
    Tendsto (fun i => deriv ((A i).variation.G (U i)) ((A i).H.P.z (U i))) atTop
      (𝓝 (deriv f (F.z s) - 2*F.z s*(-traceValue F (prior f) s))) := by
  have hz := h.crossing hs hv ht
  have hu := (hh.first.along (levels_open (hs.valid.level hv)) tendsto_id hz).sub
    ((hz.const_mul 2).mul (h.offset_limit hs hv ht hh))
  refine hu.congr fun i => ?_
  change deriv ((A i).shape (U i)) ((A i).H.P.z (U i)) -
    2*(A i).H.P.z (U i)*(A i).offset (U i) = _
  rw [Sample.shape,strip_first (g := (A i).variation.G (U i)) ((h.valid i).regular_space _)
    ((h.valid i).level _),Sample.offset,add_sub_cancel_right]

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
