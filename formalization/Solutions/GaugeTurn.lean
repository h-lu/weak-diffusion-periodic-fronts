module
public import Solutions.GaugeAssemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact drift of the centered potential and exclusion of normalized histories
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


theorem turn_limit (hs : Station d F) (hf : Anchor d w F) (hw : Speed w) :
    TurnLimit d F w := by
  intro W k K L C A h N f he hh x hx
  obtain ⟨v,hr⟩ := Twin.law hs.low hw hf
  have hg := hh.slice h
  have ht := h.response_limit hs hw he hh
  have hu := (ht x hx).sub (ht 0 zero_level)
  rw [hg.turnForcing_integral hs.low hf hr hx,
    hg.turnForcing_integral hs.low hf hr zero_level,add_sub_add_right_eq_sub,← mul_sub] at hu
  refine hu.congr fun i => ?_
  exact ((h.valid i).integrated ((h.valid i).start_lt (N i)).le hx
    (fun _ hy => h.push_int _ (h.finish_past he i) hy)).symm

theorem no_sequence (hs : Station d F) (hf : Anchor d w F) (hw : Speed w) :
    NoSequence d :=
  (no_uniform_of_turn_limit hs.low hw hf (turn_limit hs hf hw)).no_sequence

theorem no_modes (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w F)
    (hr : RigidLimit d w F) : NoModes d :=
  (no_sequence (Twin.station hs hf hr) hf hw).no_modes

theorem no_histories (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w F)
    (hr : RigidLimit d w F) : NoHistories d :=
  (no_modes hs hw hf hr).no_histories hs

end Gauge

end PastFlow

end Attract

end PeriodicFronts
