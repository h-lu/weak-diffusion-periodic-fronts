module
public import Solutions.TraceDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of every test column on the closed inner interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem gram_cauchy (hz : z ∈ levels) (S T : Test) :
    gram z S T ^ 2 ≤ gram z S S * gram z T T := by
  apply completing (gram_nonneg hz S)
  intro l
  have hh := gram_nonneg hz (mix l S (-1) T)
  rw [gram_square hz] at hh
  linarith only [hh]

theorem gram_step (hz : z ∈ levels) (S : Test) (x y : ℝ) :
    gram z S (stepTest z x y) = gram z S (probe z x) - gram z S (probe z y) := by
  rw [stepTest,gram_mix_right hz]
  ring

theorem col_difference (hz : z ∈ levels) (hp : 0 < z) (S : Test)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) :
    |gram z S (probe z x) - gram z S (probe z y)| ≤
      √(gram z S S * |distance x - distance y|) := by
  rw [← gram_step hz]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact (gram_cauchy hz S _).trans
    (mul_le_mul_of_nonneg_left (separation_bound hz hp hx hy) (gram_nonneg hz S))

theorem col_cont (hz : z ∈ levels) (hp : 0 < z) (S : Test) :
    ContinuousOn (fun x => gram z S (probe z x)) (Icc 0 z) := by
  intro x hx
  have hc := (distance_rate (shorter hz hx)).continuousAt.continuousWithinAt
    (s := Icc 0 z)
  have ht : Tendsto (fun y => √(gram z S S * |distance y - distance x|))
      (𝓝[Icc 0 z] x) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero,Real.sqrt_zero] using
      (((hc.tendsto.sub_const (distance x)).abs).const_mul (gram z S S)).sqrt
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  exact col_difference hz hp S hy hx

theorem reflect_cont {U : ℝ → ℝ} (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z)
    (he : U z = 0) (S : Test) : ContinuousOn (reflected z U S) (Icc 0 z) :=
  ((continuousOn_const.mul (hu.cont.mono (shorter hz))).sub
    (continuousOn_const.mul (col_cont hz hp S))).congr
      (fun _ hx => reflect_eq hu hz he S hx)

theorem crossing_mem (hf : f.Valid d) (hs : s ∈ band) : f.z s ∈ Icc 0 (f.z sLow) :=
  ⟨(hf.level hs).1,hf.z_anti low_band hs hs.1⟩

theorem at_crossings {U : ℝ → ℝ} (hf : f.Valid d)
    (hc : ContinuousOn U (Icc 0 (f.z sLow))) : ContinuousOn (fun s => U (f.z s)) band :=
  hc.comp hf.1.2.2.2.2.2.1 (fun _ hs => crossing_mem hf hs)

end TraceCost

end PeriodicFronts
