module
public import Solutions.GaugeSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted variance and its strict positivity on a nonzero arrival trace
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

open Reset


def spread (R f : ℝ → ℝ) := variance R (potential f)
def Sample.spread (A : Sample d) (R : ℝ → ℝ) (t : ℝ) := Gauge.spread R (A.shape t)

theorem Slice.spread_nonneg (hf : Slice f C) (hr : Law d F w v) :
    0 ≤ spread (Reset.ρ F w v) f :=
  hr.variance_nonneg hf.green

theorem Slice.spread_le (hf : Slice f C) (hr : Law d F w v)
    (hM : 0 < M) (hm : ∀ x ∈ levels, Reset.ρ F w v x ≤ M) :
    spread (Reset.ρ F w v) f ≤ M*(∫ x in levels, C*C*Green.size x^2) := by
  refine (hr.variance_bound hf.green hm).trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hf.green.square_integrable (Green.size_sq_integrable.const_mul _)
      measurableSet_Ico ?_) hM.le)
  intro x hx
  rw [Green.square,sq]
  exact (le_abs_self _).trans (hf.growth.product hf.growth hx)

theorem Snapshot.spread_limit (hs : Snapshot A T f) (h : UniformBatch A W k K L C)
    (hr : Law d F w v) :
    Tendsto (fun i => (A i).spread (Reset.ρ F w v) (T i)) atTop
      (𝓝 (spread (Reset.ρ F w v) f)) :=
  Twin.Weighted.variance_limit hr (fun i => (h.slice (hs.past i)).growth)
    (hs.height.mono (fun _ hx => levels_open hx))

theorem Snapshot.spread_pos (hs : Snapshot A T f) (h : UniformBatch A W k K L C)
    (hr : Law d F w v) (he : ¬EqOn f (fun _ => 0) openLevels) :
    0 < spread (Reset.ρ F w v) f := by
  have hf := hs.slice h
  refine (hf.spread_nonneg hr).lt_of_ne (fun hz => he (hs.zero_test h.toBatch ?_))
  have hv := Twin.Weighted.flat hr hf.growth hf.zero_at_origin hz.symm
  intro x hx
  have hh : f x/B x = 0 := hv hx
  exact (div_eq_zero_iff.mp hh).resolve_right (B_pos (levels_open hx)).ne'

theorem UniformBatch.spread_bdd (h : UniformBatch A W k K L C) (hr : Law d F w v)
    (i : ℕ) : BddAbove ((fun n => (A i).spread (Reset.ρ F w v) ((A i).H.start n)) ''
      Iic (A i).last) := by
  obtain ⟨M,hM,hm⟩ := hr.rho_bound
  refine ⟨M*(∫ x in levels, C*C*Green.size x^2),?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact (h.slice (i := i) (t := (A i).H.start n)
    ((h.valid i).fst.inc.monotone (by change n ≤ (A i).last at hn; omega :
      2*n ≤ 2*(A i).last))).spread_le hr hM hm


end Gauge

end PastFlow

end Attract

end PeriodicFronts
