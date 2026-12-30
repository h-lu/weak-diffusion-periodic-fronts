module
public import Solutions.GaugePeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted control of an exact normalized change over one turn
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


def Sample.change (A : Sample d) (l r x : ℝ) :=
  (potential (A.shape r) x - potential (A.shape l) x)/A.ε

def change (A : ℕ → Sample d) (N : ℕ → ℤ) (i : ℕ) :=
  (A i).change ((diagonal A).start N i) ((diagonal A).finish N i)

theorem Sample.change_eq (A : Sample d) (l r x : ℝ) :
    A.change l r x = ((A.shape r x-A.shape l x)/A.ε)/B x := by
  rw [change,potential,potential,← sub_div,div_right_comm]

theorem UniformBatch.change_growth (h : UniformBatch A W k K L C)
    (he : Earlier A N) (i : ℕ) :
    Growth (change A N i) (2*Sample.fluxC k L C*(2*W.long)) := by
  let l := (diagonal A).start N i
  let r := (diagonal A).finish N i
  have hh := h.valid i
  have ha : l ≤ r := (hh.start_lt (N i)).le
  have hr : r ≤ (A i).cutoff := h.finish_past he i
  have hs : r-l ≤ 2*W.long := hh.span (N i)
  have hf := Sample.fluxC_pos h.pos h.grad_pos h.bound_pos
  have hw := W.pos.trans_le W.ordered
  refine ⟨((h.slice hr).growth.cont.sub
    (h.slice (ha.trans hr)).growth.cont).div_const _,fun x hx => ?_⟩
  rw [change,Sample.change_eq]
  apply scaled_size (by positivity) hx
  rw [abs_div,abs_of_pos hh.visc,div_le_iff₀ hh.visc]
  have ho := levels_open hx
  have hp := Barrier.positive weight ho
  have hu := hh.visc
  exact ((h.increment ha hr ho).trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq
    (by ring)

theorem UniformBatch.pair_change (h : UniformBatch A W k K L C)
    (hr : Law d F w v) (he : Earlier A N) (i : ℕ) :
    let A₀ := A i
    let l := (diagonal A).start N i
    let r := (diagonal A).finish N i
    A₀.balance (Reset.ρ F w v) l r =
      bracket (centeredTest (Reset.ρ F w v) (potential (A₀.shape l)) (potential (A₀.shape r)))
        (change A N i) := by
  have hf := (h.slice (h.start_past he i)).growth
  have hg := (h.slice (h.finish_past he i)).growth
  simp only [Sample.balance,Sample.spread,spread,← Twin.Weighted.centered_pair hr hf hg,
    change,Sample.change,bracket,← mul_div_assoc,integral_div]


end Gauge

end PastFlow

end Attract

end PeriodicFronts
