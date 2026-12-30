module
public import Solutions.GaugeTimeIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Testing the pressure separately on each past leg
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


variable {I : Set ℝ} {m : ℝ → ℝ}

theorem segment_past (he : Earlier A N) (seg : Segment A W N T U I) : Past A U :=
  h.in_past he fun i => (seg.contained i (right_mem_Icc.mpr
    (sub_pos.mp (W.pos.trans_le (seg.length i).1)).le)).2

theorem on_segment (hs : Station d F) (he : Earlier A N)
    (hh : Snapshot A ((diagonal A).start N) f)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (seg : Segment A W N T U I) :
    Tendsto (fun i => ∫ t in Icc (T i) (U i),
      (A i).branchError (clockTest F m x) (turnForcing F f x) x t) atTop (𝓝 0) := by
  have hp := clockTest_cont hm hs.valid hx
  have hg := (hh.slice h).turnForcing_cont hs.valid hx
  obtain ⟨D,hD⟩ := clampBand_bound hp
  obtain ⟨M,hM⟩ := clampBand_bound hg
  have hr := h.segment_past he seg
  refine segment_zero seg.length (fun i => h.branch_int _ (hr i) hx hp hg)
    (fun i t ht => h.branch_bound (ht.2.trans (hr i)) hx hD hM) fun y hy => ?_
  have hu (i : ℕ) : insideTime T U y i ∈ Icc (T i) (U i) := by
    have ht := leg_interior (seg.length i) hy
    have hv := leg_margin W hy
    exact ⟨(le_add_of_nonneg_right hv.le).trans ht.1,(le_add_of_nonneg_right hv.le).trans ht.2⟩
  have ho := h.during (T := insideTime T U y) (N := N) fun i => seg.contained i (hu i)
  have hq := h.freeze hh (show Past A (insideTime T U y) from fun i => (hu i).2.trans (hr i)) ho
  exact h.branch_zero hs hq hm hx (seg.branch y hy) (seg.field y hy)

theorem segment_response (hs : Station d F) (he : Earlier A N)
    (hh : Snapshot A ((diagonal A).start N) f)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (seg : Segment A W N T U I) :
    Tendsto (fun i => (A i).integral (T i) (U i) x -
      (∫ t in Icc (T i) (U i), (diagonal A).observed (turnForcing F f x) i t)) atTop (𝓝 0) := by
  have hp := clockTest_cont hm hs.valid hx
  have hg := (hh.slice h).turnForcing_cont hs.valid hx
  have hl (i : ℕ) := (sub_pos.mp (W.pos.trans_le (seg.length i).1)).le
  have hr := h.segment_past he seg
  have hc := h.clock_test hl (fun i => (seg.length i).2) hr (clampBand_cont hp).continuousOn
  have ht := (h.on_segment hs he hh hm hx seg).add hc
  rw [zero_add] at ht
  exact ht.congr fun i => h.integrate_error _ (hr i) hx hp hg

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
