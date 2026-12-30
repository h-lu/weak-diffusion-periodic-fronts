module
public import Solutions.GaugeLegLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Adding both branch integrals and taking the turn limit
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

theorem sum_legs (hg : ContinuousOn g band) (hx : x ∈ levels) (he : Earlier A N) (i : ℕ) :
    (A i).integral ((diagonal A).start N i) ((diagonal A).middle N i) x -
      (∫ t in Icc ((diagonal A).start N i) ((diagonal A).middle N i), (diagonal A).observed g i t) +
    ((A i).integral ((diagonal A).middle N i) ((diagonal A).finish N i) x -
      (∫ t in Icc ((diagonal A).middle N i) ((diagonal A).finish N i), (diagonal A).observed g i t)) +
      (∫ t in Icc ((diagonal A).start N i) ((diagonal A).finish N i), (diagonal A).observed g i t) =
    (A i).integral ((diagonal A).start N i) ((diagonal A).finish N i) x := by
  have hi := (h.valid i).order (N i)
  have ha : (diagonal A).start N i ≤ (diagonal A).middle N i := hi.1.le
  have hb : (diagonal A).middle N i ≤ (diagonal A).finish N i := hi.2.le
  have hp := h.finish_past he i
  unfold Sample.integral
  rw [← join_legs ha hb (h.observed_int i _ _ hg) (h.observed_int i _ _ hg),
    ← join_legs ha hb (h.push_int _ (hb.trans hp) hx) (h.push_int _ hp hx)]
  ring

theorem response_limit (hs : Station d F) (hw : Speed w)
    (he : Earlier A N) (hh : Snapshot A ((diagonal A).start N) f) :
    ∀ x ∈ levels,
      Tendsto (fun i => (A i).integral ((diagonal A).start N i) ((diagonal A).finish N i) x) atTop
        (𝓝 (∫ s in band, w s * F.j s * turnForcing F f x s)) := by
  intro x hx
  obtain ⟨m,v,ho,_⟩ := hw.1
  have hl := h.segment_response hs he hh ho.select_left hx (h.left_segment hs.low he)
  have hr := h.segment_response hs he hh ho.select_right hx (h.right_segment hs.low he)
  have hg := (hh.slice h).turnForcing_cont hs.valid hx
  have ht := (hl.add hr).add (h.transfer hs hw N hg)
  rw [zero_add,zero_add] at ht
  exact ht.congr (h.sum_legs hg hx he)

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
