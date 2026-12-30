module
public import Solutions.GaugeInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous tests of the clock across a bounded past interval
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

theorem small_against (hg : Continuous g) (ht : Past A T) :
    Tendsto (fun i => (A i).obs (T i) * (A i).H.weightAt g (T i)) atTop (𝓝 0) := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-14:ℝ) 14).Nonempty from ⟨0,by norm_num⟩) hg.abs.continuousOn
  have hh := small_mul_bounded (v := fun i => (A i).H.weightAt g (T i))
    (h.obs_zero ht) (C := |g z|) (Eventually.of_forall
      fun i => hz ((h.est i).observed_mem (T i)))
  exact hh.congr fun _ => mul_comm _ _

theorem polynomial_read (hl : ∀ i, T i ≤ U i) (hu : ∀ i, U i-T i ≤ D) (hr : Past A U) (P : Polynomial ℝ) :
    Tendsto (fun i => (A i).readTest (T i) (U i) (fun x => P.eval x)) atTop (𝓝 0) := by
  let J := fun i => (A i).errorTerm (fun x => P.derivative.eval x)
  have he (S : ℕ → ℝ) (hs : ∀ i, S i ∈ Icc (T i) (U i)) : Tendsto (fun i => J i (S i)) atTop (𝓝 0) := by
    have ht := small_mul_bounded (v := fun i => (A i).H.vel₁ (S i))
      (h.small_against (poly_cont P.derivative) (show Past A S from fun i => (hs i).2.trans (hr i)))
      (Eventually.of_forall fun i => (h.est i).vel₁_bound (S i))
    refine ht.congr fun i => ?_
    unfold J Sample.errorTerm
    ring
  have hh := ((h.small_against (poly_cont P) hr).sub
    (h.small_against (poly_cont P) (show Past A T from fun i => (hl i).trans (hr i)))).sub (integral_short (J := J) hl hu he)
  rw [sub_zero,sub_zero] at hh
  exact hh.congr fun i => (eq_sub_of_add_eq
    ((h.est i).read_parts (hl i) (hr i) P)).symm

theorem clock_test (hl : ∀ i, T i ≤ U i) (hu : ∀ i, U i-T i ≤ D) (hr : Past A U)
    (hg : ContinuousOn g (Icc (-14) 14)) :
    Tendsto (fun i => (A i).readTest (T i) (U i) g) atTop (𝓝 0) :=
  polynomial_extension (J := fun i => (A i).readTest (T i) (U i)) hg
    (fun i P _ hd hp => (h.est i).read_error (hr i) (hl i) (hu i) hg P hd hp)
    (h.polynomial_read hl hu hr)

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
