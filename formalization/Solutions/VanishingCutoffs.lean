module
public import Solutions.InteriorTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dominated convergence for errors from smooth truncation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
variable {p : ℝ≥0∞} {g h : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

structure VanishFactor (g : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (g i)
  limit : ∀ x, Tendsto (fun i => g i x) atTop (𝓝 0)
  bound : ∃ C : ℝ, ∀ i x, |g i x| ≤ C

structure VanishLp (p : ℝ≥0∞) (g : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (g i)
  limit : ∀ x, Tendsto (fun i => g i x) atTop (𝓝 0)
  bound : ∃ u, MemLp u p (volume : Measure ℝ) ∧ ∀ i x, |g i x| ≤ u x

theorem VanishFactor.const {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    VanishFactor (fun i _ => a i) := by
  obtain ⟨C,hC⟩ := ha.abs.bddAbove_range
  exact ⟨fun _ => continuous_const,fun _ => ha,C,fun i _ => hC (mem_range_self i)⟩

theorem VanishFactor.mul (h : VanishFactor g) (hc : Continuous f) (hf : MemLp f p volume) :
    VanishLp p (fun i z => g i z * f z) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨fun i => (h.cont i).mul hc,fun x => ?_,fun z => C*|f z|,hf.abs.const_mul _,?_⟩
  · simpa only [zero_mul] using (h.limit x).mul_const (f x)
  exact fun i x => (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hC i x) (abs_nonneg _))

namespace VanishLp

theorem mem (h : VanishLp p g) (i : ℕ) : MemLp (g i) p volume := by
  obtain ⟨v,hv,hv'⟩ := h.bound
  exact hv.mono (h.cont i).aestronglyMeasurable
    (Eventually.of_forall fun z => (hv' i z).trans (le_abs_self _))

theorem plus (hg : VanishLp p g) (hh : VanishLp p h) :
    VanishLp p (fun i x => g i x+h i x) := by
  obtain ⟨v,hv,hv'⟩ := hg.bound
  obtain ⟨w,hw,hw'⟩ := hh.bound
  refine ⟨fun i => (hg.cont i).add (hh.cont i),fun z => ?_,_,hv.add hw,fun i z =>
    (abs_add_le _ _).trans (add_le_add (hv' i z) (hw' i z))⟩
  simpa only [add_zero] using (hg.limit z).add (hh.limit z)

theorem sub (hg : VanishLp p g) (hh : VanishLp p h) :
    VanishLp p (fun i x => g i x-h i x) := by
  obtain ⟨v,hv,hv'⟩ := hg.bound
  obtain ⟨w,hw,hw'⟩ := hh.bound
  refine ⟨fun i => (hg.cont i).sub (hh.cont i),fun z => ?_,_,hv.add hw,fun i z =>
    (abs_sub _ _).trans (add_le_add (hv' i z) (hw' i z))⟩
  simpa only [sub_zero] using (hg.limit z).sub (hh.limit z)

theorem tendsto_abs (hg : VanishLp 1 g) :
    Tendsto (fun i => ∫ z, |g i z|) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv'⟩ := hg.bound
  have h := tendsto_integral_of_dominated_convergence (F := fun i z => |g i z|)
    (f := fun _ => 0) v (fun i => (hg.cont i).abs.aestronglyMeasurable)
    (memLp_one_iff_integrable.mp hv) (fun i => Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,abs_abs] using hv' i z)
    (Eventually.of_forall fun z => by simpa only [abs_zero] using (hg.limit z).abs)
  simpa only [integral_zero] using h

theorem tendsto_integral (hg : VanishLp 1 g) :
    Tendsto (fun i => ∫ z, g i z) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv'⟩ := hg.bound
  have h := tendsto_integral_of_dominated_convergence (F := g) (f := fun _ => 0) v
    (fun i => (hg.cont i).aestronglyMeasurable) (memLp_one_iff_integrable.mp hv)
    (fun i => Eventually.of_forall (hv' i)) (Eventually.of_forall hg.limit)
  simpa only [integral_zero] using h

theorem tendsto_size₂ (hg : VanishLp 2 g) :
    Tendsto (fun i => size₂ (g i)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv'⟩ := hg.bound
  have hi := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have h := tendsto_integral_of_dominated_convergence (F := fun i z => (g i z)^2)
    (f := fun _ => 0) _ (fun i => ((hg.cont i).pow 2).aestronglyMeasurable) hi
    (fun i => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv' i z) _)
    (Eventually.of_forall fun z => by simpa using (hg.limit z).pow 2)
  simp only [integral_zero] at h
  simpa only [← size₂_sq (hg.mem _),sqrt_sq (size₂_nn _),sqrt_zero] using h.sqrt

end VanishLp
end PeriodicFronts
