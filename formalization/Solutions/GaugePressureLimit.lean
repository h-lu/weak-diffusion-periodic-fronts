module
public import Solutions.GaugeTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure and velocity at a moving crossing and a fixed level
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


def Sample.ratioAt (A : Sample d) (t x : ℝ) := A.pressure t x / B x

namespace Batch
variable (h : Batch A W k K)
include h
variable (hs : Station d F) (hv : s ∈ band)
  (ht : Tendsto ((diagonal A).sensed U) atTop (𝓝 s))
include hs hv ht

theorem crossing : Tendsto (fun i => (A i).H.P.z (U i)) atTop (𝓝 (F.z s)) :=
  (continuous_snd.tendsto _).comp (hs.read (h.primary U) hv ht)

theorem pressure_limit {X₁ : ℕ → ℝ} (hx : x ∈ levels) (hl : Tendsto X₁ atTop (𝓝 x)) :
    Tendsto (fun i => (A i).pressure (U i) (X₁ i)) atTop (𝓝 (1/F.vel s x)) :=
  tendsto_const_nhds.div (hs.slope_limit (h.primary U) hv ht hx hl)
    (hs.valid.vel_pos hv hx).ne'

theorem ratio_limit (hx : x ∈ levels) :
    Tendsto (fun i => (A i).ratioAt (U i) x) atTop (𝓝 (F.P s x)) := by
  rw [show F.P s x = 1/F.vel s x/B x by rw [Shape.P,Shape.vel,div_div,mul_comm (B x)]]
  exact (h.pressure_limit hs hv ht hx tendsto_const_nhds).div_const _

theorem sensor_velocity (he : Tendsto ((diagonal A).charge U) atTop (𝓝 a)) :
    Tendsto (fun i => (A i).H.vel₁ (U i)) atTop
      (𝓝 (B (F.z s)*PeriodicFronts.F a)) := by
  have hz := h.crossing hs hv ht
  have hh := ((B_cont.tendsto _).comp hz).mul (he.const_mul 7)
  have hp := h.pressure_limit hs hv ht (hs.valid.level hv) hz
  have hr := hh.add ((h.approach.2.1.const_mul 2).mul hp)
  rw [mul_zero,zero_mul,add_zero] at hr
  exact hr.congr fun i => ((h.valid i).vel₁_eq _).symm

end Batch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
