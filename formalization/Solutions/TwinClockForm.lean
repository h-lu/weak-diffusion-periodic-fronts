module
public import Solutions.TwinDerivativeZ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# First variation of the branch clock and the frozen pressure response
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

def clockRate (F : Shape) (f : ℝ → ℝ) (s : ℝ) := -geomDiff F f s/B (F.z s)

def response (F : Shape) (f : ℝ → ℝ) (x s : ℝ) :=
  2*(F.P s x^2*(B x*traceValue F f s)+clockRate F f s*F.P s x)

theorem trace_cont (hf : F.Valid d) (hc : ContinuousOn f openLevels) :
    ContinuousOn (traceValue F f) band := by
  have ht : ContinuousOn (profile f) openLevels :=
    fun _ hx => (profile_deriv hc hx).continuousAt.continuousWithinAt
  exact ht.comp hf.1.2.2.2.2.2.1 fun _ hs => levels_open (hf.level hs)

theorem clock_cont (hf : F.Valid d) (hc : ContinuousOn f openLevels) :
    ContinuousOn (clockRate F f) band := by
  have hz : ContinuousOn F.z band := hf.1.2.2.2.2.2.1
  have hu := hf.1.1.comp hz (fun _ hs => hf.level hs)
  have hv := hc.comp hz (fun _ hs => levels_open (hf.level hs))
  have hq : ContinuousOn (crossDiff F f) band :=
    ((((trace_cont hf hc).neg.mul hz).add hv).neg).div (hu.add hf.r_cont)
      (fun _ hs => (hf.vel_pos hs (hf.level hs)).ne')
  exact (((hz.add hz).neg.mul hq).neg).div (B_cont.comp_continuousOn hz)
    (fun _ hs => (B_pos (levels_open (hf.level hs))).ne')

theorem response_cont (hf : F.Valid d) (hc : ContinuousOn f openLevels)
    (hx : x ∈ levels) : ContinuousOn (response F f x) band := by
  have hp := hf.P_cont hx
  exact continuousOn_const.mul (((hp.pow 2).mul (continuousOn_const.mul
    (trace_cont hf hc))).add ((clock_cont hf hc).mul hp))

theorem trace_deriv (hf : F.Valid d) (hc : ContinuousOn f openLevels)
    (hv : s ∈ Ioo sLow sHigh) :
    HasDerivAt (traceValue F f) (-clockRate F f s*F.j s) s := by
  have hs := Ioo_subset_Icc_self hv
  have hz := levels_open (hf.level hs)
  refine ((profile_deriv hc hz).comp s (cross_deriv hf hv)).congr_deriv ?_
  unfold clockRate geomDiff crossDiff traceValue
  ring

theorem response_deriv (hf : F.Valid d) (hc : ContinuousOn f openLevels)
    (hx : x ∈ levels) (hv : s ∈ Ioo sLow sHigh) :
    HasDerivAt (fun t => -2*(F.P t x * traceValue F f t)) (F.j s * response F f x s) s := by
  refine (((pressure_deriv hf hv hx).fun_mul (trace_deriv hf hc hv)).const_mul (-2)).congr_deriv ?_
  unfold response
  ring

theorem response_form (hf : F.Valid d) (hw : Speed w) (hc : ContinuousOn f openLevels)
    (hx : x ∈ levels) :
    (∫ s in band, w s * F.j s * response F f x s) =
      2*Moving.form w (fun s => F.P s x * traceValue F f s) := by
  have he := Moving.by_parts (H := fun s => -2*(F.P s x * traceValue F f s))
    (V := fun s => F.j s * response F f x s)
    hw (continuousOn_const.mul ((hf.P_cont hx).mul (trace_cont hf hc)))
    (hf.j_cont.mul (response_cont hf hc hx)) (fun _ hv => response_deriv hf hc hx hv)
  rw [Moving.form_scale] at he
  simp only [mul_assoc]
  exact he.trans (by ring)

end Twin

end PeriodicFronts
