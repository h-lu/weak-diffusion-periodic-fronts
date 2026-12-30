module
public import Solutions.GaugeBranchLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrable branch error and exact splitting of its time integral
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


open Sample (fluxC readingC)
variable {p : ℝ → ℝ}

theorem push_bound (ht : t ≤ (A i).cutoff) (hx : x ∈ levels) :
    |(A i).push t x| ≤ fluxC k L C*Green.size x :=
  scaled_size (Sample.fluxC_pos h.pos h.grad_pos h.bound_pos).le hx (h.flux ht (levels_open hx))

theorem push_int (l : ℝ) (hr : r ≤ (A i).cutoff) (hx : x ∈ levels) :
    IntegrableOn (fun t => (A i).push t x) (Icc l r) :=
  (h.valid i).integrable _ _ (fun _ ht => (h.valid i).push_cont ht (levels_open hx))
    (fun _ ht => h.push_bound (ht.2.trans hr) hx)

theorem observed_int (i : ℕ) (l r : ℝ) (hg : ContinuousOn g band) :
    IntegrableOn ((diagonal A).observed g i) (Icc l r) :=
  ((h.valid i).weight_cont (clampBand_cont hg).continuousOn).continuousOn.integrableOn_compact
    isCompact_Icc

theorem branch_int (l : ℝ) (hr : r ≤ (A i).cutoff) (hx : x ∈ levels)
    (hp : ContinuousOn p band) (hg : ContinuousOn g band) :
    IntegrableOn ((A i).branchError p g x) (Icc l r) :=
  ((h.push_int l hr hx).sub (h.observed_int i l r hg)).sub
    ((h.est i).weight_int (clampBand_cont hp).continuousOn l hr)

theorem branch_bound (ht : t ≤ (A i).cutoff) (hx : x ∈ levels)
    (hp : ∀ s, |clampBand p s| ≤ D) (hg : ∀ s, |clampBand g s| ≤ M) :
    |(A i).branchError p g x t| ≤ fluxC k L C*Green.size x + M + readingC k L (unitC k)*D := by
  unfold Sample.branchError Twin.Coupling.weightAt
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (h.push_bound ht hx) (hg _))) ?_)
  rw [abs_mul]
  exact mul_le_mul ((h.est i).reading_bound ht) (hp _) (abs_nonneg _)
    ((abs_nonneg _).trans ((h.est i).reading_bound ht))

theorem integrate_error (l : ℝ) (hr : r ≤ (A i).cutoff) (hx : x ∈ levels)
    (hp : ContinuousOn p band) (hg : ContinuousOn g band) :
    (∫ t in Icc l r, (A i).branchError p g x t) + (A i).readTest l r (clampBand p) =
      (A i).integral l r x - (∫ t in Icc l r, (diagonal A).observed g i t) := by
  have hi := h.push_int l hr hx
  have hj : IntegrableOn ((A i).H.weightAt (clampBand g)) (Icc l r) := h.observed_int i l r hg
  have hk := (h.est i).weight_int (clampBand_cont hp).continuousOn l hr
  unfold Sample.branchError Sample.readTest Sample.integral
  have hs : IntegrableOn (fun t => (A i).push t x - (A i).H.weightAt (clampBand g) t)
      (Icc l r) := hi.sub hj
  rw [integral_sub hs hk,sub_add_cancel,integral_sub hi hj]
  rfl

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
