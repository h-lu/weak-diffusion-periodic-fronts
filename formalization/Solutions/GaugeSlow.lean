module
public import Solutions.GaugeFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The centered shape changes at order ε on each bounded time interval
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


open Barrier
open Sample (fluxC)

theorem flux (ht : t ≤ (A i).cutoff) (hx : x ∈ openLevels) :
    |(A i).flux t x| ≤ fluxC k L C*cap weight x :=
  (h.est i).flux_le ht (h.weighted i t ht) hx

theorem shape_speed (ht : t ≤ (A i).cutoff) (hx : x ∈ openLevels) :
    |(A i).ε*((A i).flux t x-(A i).flux t 0*B x)| ≤ (A i).ε*(2*fluxC k L C*cap weight x) := by
  have hp := Sample.fluxC_pos h.pos h.grad_pos h.bound_pos
  have he := (h.valid i).visc
  have hh := h.flux ht (levels_open zero_level)
  rw [cap,show B 0 = 1 by norm_num [B],Real.one_rpow,mul_one] at hh
  rw [abs_mul,abs_of_pos he]
  apply mul_le_mul_of_nonneg_left _ he.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (B_pos hx)]
  linarith only [h.flux ht hx,mul_le_mul hh (inner hx) (B_pos hx).le hp.le]

theorem increment (hl : l ≤ r) (hr : r ≤ (A i).cutoff) (hx : x ∈ openLevels) :
    |(A i).shape r x - (A i).shape l x| ≤ (A i).ε*(2*fluxC k L C*cap weight x)*(r-l) := by
  have hh := h.valid i
  refine left_rate_bound (f := fun u => (A i).shape u x) hl ?_ ?_
  · have hm : MapsTo (fun u => (u,x)) (Icc l r) (Icc l r ×ˢ openLevels) := fun _ hu => ⟨hu,hx⟩
    exact (hh.shape_cont _).comp (continuous_id'.prodMk continuous_const).continuousOn hm
  intro u hu
  exact ⟨_,hh.shape_rate u hx,h.shape_speed (hu.2.trans hr) hx⟩

theorem offset_zero (hu : Past A U) (ho : Twin.Offset T U D) (hx : x ∈ openLevels) :
    Tendsto (fun i => (A i).shape (T i) x-(A i).shape (U i) x) atTop (𝓝 0) := by
  have hp := Sample.fluxC_pos h.pos h.grad_pos h.bound_pos
  have hb := positive weight hx
  have hh := (h.approach.2.1.mul_const (2*fluxC k L C*cap weight x)).mul_const D
  rw [zero_mul,zero_mul] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [ho] with i hi
  have he := (h.valid i).visc
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (h.increment hi.1 (hu i) hx).trans (mul_le_mul_of_nonneg_left hi.2 (by positivity))

theorem offset_eq (hs : Snapshot A T f) (ht : Snapshot A U g) (ho : Twin.Offset T U D) :
    EqOn f g openLevels :=
  hs.transfer_zero ht (fun _ hx => h.offset_zero ht.past ho hx)


end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
