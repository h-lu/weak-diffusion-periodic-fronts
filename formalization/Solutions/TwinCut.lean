module
public import Solutions.TwinTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform endpoint truncation for spatial integrals of products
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

theorem tail_small (C : ℝ) :
    Tendsto (fun b => ∫ x in Ico b 1, C*Green.size x^2) (𝓝[<] 1) (𝓝 0) := by
  have ha := Green.power_limit (show (0:ℝ) < -1/2+1 by norm_num)
  have hb := (ha.div_const (-1/2+1)).const_mul C
  rw [zero_div,mul_zero] at hb
  refine hb.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with b hb
  rw [integral_const_mul,← (Green.power_tail (show (-1:ℝ) < -1/2 by norm_num) hb).2]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx =>
    (Green.size_sq ⟨hb.1.trans hx.1,hx.2⟩).symm

theorem cut_bound (hc : ContinuousOn f levels)
    (hd : ∀ x ∈ levels, |f x| ≤ C*Green.size x^2) (hb : b ∈ levels) :
    |(∫ x in levels, f x) - ∫ x in Icc 0 b, f x| ≤ ∫ x in Ico b 1, C*Green.size x^2 := by
  have hi := Green.integrable_by_square hc hd
  have hl := hi.mono_set (Ico_subset_Ico_right hb.2.le)
  have hr := hi.mono_set (Ico_subset_Ico_left hb.1)
  have he : (∫ x in Icc 0 b, f x) = (∫ x in Ico 0 b, f x) := by
    rw [integral_Icc_eq_integral_Ioc,integral_Ico_eq_integral_Ioc]
  rw [he,levels,← Ico_union_Ico_eq_Ico hb.1 hb.2.le,
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico hl hr,add_sub_cancel_left]
  apply abs_integral_le_integral_abs.trans
  exact setIntegral_mono_on hr.abs
    ((Green.size_sq_integrable.mono_set (Ico_subset_Ico_left hb.1)).const_mul C)
    measurableSet_Ico (fun _ hx => hd _ ⟨hb.1.trans hx.1,hx.2⟩)

theorem cut_limit {G : ℕ → ℝ → ℝ} (hc : ∀ i, ContinuousOn (G i) levels)
    (hd : ∀ i x, x ∈ levels → |G i x| ≤ C*Green.size x^2)
    (ht : ∀ b ∈ levels, Tendsto (fun i => ∫ x in Icc 0 b, G i x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in levels, G i x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hn : ∀ᶠ b in 𝓝[<] (1:ℝ), b ∈ levels := Ico_mem_nhdsLT (by norm_num)
  obtain ⟨b,hb,hu⟩ := (hn.and ((tail_small C).eventually_lt_const (half_pos he))).exists
  filter_upwards [Metric.tendsto_nhds.mp (ht b hb) _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero] at hi ⊢
  have h := abs_add_le ((∫ x in levels, G i x)-(∫ x in Icc 0 b, G i x))
    (∫ x in Icc 0 b, G i x)
  rw [sub_add_cancel] at h
  linarith only [hi,hu,h,cut_bound (hc i) (hd i) hb]

end Twin

end PeriodicFronts
