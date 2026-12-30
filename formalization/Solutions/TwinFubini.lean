module
public import Solutions.TwinModulated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Changing the order in a weighted space and time integral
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

variable {J : ℝ → ℝ → ℝ}

theorem integrated_cont (hc : ∀ t x, x ∈ openLevels →
    ContinuousAt (Function.uncurry J) (t,x)) (hl : l ≤ r) :
    ContinuousOn (fun x => ∫ t in Icc l r, J t x) levels := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl]
  have ht (x : ℝ) (hx : x ∈ openLevels) : Continuous (fun t => J t x) :=
    continuous_iff_continuousAt.mpr fun t => (hc t x hx).comp (x := t)
      (f := fun s => (s,x)) (continuousAt_id.prodMk continuousAt_const)
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (F := fun x t => J t x) (f := fun t => J t x)
  · filter_upwards [isOpen_Ioo.eventually_mem (levels_open hx)] with y hy
    exact (ht y hy).continuousOn
  apply uniform_of_product_limit isCompact_uIcc (ht x (levels_open hx)).continuousOn
  intro t _
  exact (hc t x (levels_open hx)).tendsto.comp (tendsto_snd.prodMk_nhds tendsto_fst)

theorem bracket_swap (hg : Growth g D) (hc : ∀ t x, x ∈ openLevels →
    ContinuousAt (Function.uncurry J) (t,x)) (hb : ∀ t, Growth (J t) C) (l r : ℝ) :
    bracket g (fun x => ∫ t in Icc l r, J t x) = ∫ t in Icc l r, bracket g (J t) := by
  let P := fun p : ℝ × ℝ => g p.2*J p.1 p.2
  let μ := volume.restrict (Icc l r)
  let ν := volume.restrict levels
  have h₁ : ContinuousOn P (Icc l r ×ˢ levels) :=
    (hg.cont.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Icc l r ×ˢ levels) => hp.2).mul
      (fun p hp => (hc p.1 p.2 (levels_open hp.2)).continuousWithinAt)
  have hm : AEStronglyMeasurable P (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    exact h₁.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ico)
  have hu : Integrable (fun _ => (1:ℝ)) μ := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hv : Integrable (fun x => D*C*Green.size x^2) ν := Green.size_sq_integrable.const_mul _
  have hi : Integrable P (μ.prod ν) := by
    refine (hu.mul_prod hv).mono' hm ?_
    have ha : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Icc l r ∧ p.2 ∈ levels := by
      unfold μ ν
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)
    filter_upwards [ha] with p hp
    simp only [P,Real.norm_eq_abs,one_mul]
    exact hg.product (hb p.1) hp.2
  simp only [bracket,← integral_const_mul]
  exact (integral_integral_swap hi).symm

end Twin

end PeriodicFronts
