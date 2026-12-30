module
public import Solutions.TwinBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Passage to the weak pressure response on each leg
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

variable {I : Set ℝ} {m : ℝ → ℝ}

theorem Coupling.Good.integrate_error (h₀ : H.Good W V k K ε η) (ha : 0 < H.amp)
    (l r : ℝ) (hx : x ∈ levels) {p : ℝ → ℝ} (hp : ContinuousOn p band)
    (hg : ContinuousOn g band) :
    (∫ t in Icc l r, H.branchError p g x t) + H.readTest l r (clampBand p) =
      H.remTime l r x - (∫ t in Icc l r, H.weightAt (clampBand g) t) := by
  have hi := h₀.rem_int ha l r hx
  have hj : IntegrableOn (H.weightAt (clampBand g)) (Icc l r) :=
    (h₀.weight_cont (clampBand_cont hg).continuousOn).continuousOn.integrableOn_compact isCompact_Icc
  have hk := h₀.weight_int ha (clampBand_cont hp).continuousOn l r
  unfold branchError readTest remTime
  have hs : IntegrableOn (fun t => H.remainder t x - H.weightAt (clampBand g) t) (Icc l r) :=
    hi.sub hj
  rw [integral_sub hs hk,sub_add_cancel,integral_sub hi hj]

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem on_segment (hs : Station d F) (hh : Trace A (A.start N) f)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (seg : A.Segment W N T U I) :
    Tendsto (fun i => ∫ t in Icc (T i) (U i),
      (A.H i).branchError (clockTest F m x) (response F f x) x t) atTop (𝓝 0) := by
  have hp := clockTest_cont hm hs.valid hx
  have hg := response_cont hs.valid hh.cont hx
  obtain ⟨D,hD⟩ := clampBand_bound hp
  obtain ⟨M,hM⟩ := clampBand_bound hg
  refine leg_zero seg.length (fun i => (h₀.good i).branch_int (h₀.pos i) _ _ hx hp hg)
    (fun i t => (h₀.good i).branch_bound (h₀.pos i) t hx hD hM) fun y hy => ?_
  have hu : Offset (A.start N) (insideTime T U y) (2*W.long) := by
    refine h₀.during fun i => seg.contained i ?_
    have ht := leg_interior (seg.length i) hy
    have hv := leg_margin W hy
    exact ⟨(le_add_of_nonneg_right hv.le).trans ht.1,(le_add_of_nonneg_right hv.le).trans ht.2⟩
  exact h₀.branch_zero hs hh hu hm hx (seg.branch y hy) (seg.field y hy)

theorem segment_response (hs : Station d F) (hh : Trace A (A.start N) f)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (seg : A.Segment W N T U I) :
    Tendsto (fun i => (A.H i).remTime (T i) (U i) x -
      (∫ t in Icc (T i) (U i), A.observed (response F f x) i t)) atTop (𝓝 0) := by
  have hp := clockTest_cont hm hs.valid hx
  have hg := response_cont hs.valid hh.cont hx
  have hl (i : ℕ) := (sub_pos.mp (W.pos.trans_le (seg.length i).1)).le
  have hc := h₀.clock_test hl (fun i => (seg.length i).2) (clampBand_cont hp).continuousOn
  have ht := (h₀.on_segment hs hh hm hx seg).add hc
  rw [zero_add] at ht
  exact ht.congr fun i => (h₀.good i).integrate_error (h₀.pos i) _ _ hx hp hg

end Family.Valid

end Twin

end PeriodicFronts
