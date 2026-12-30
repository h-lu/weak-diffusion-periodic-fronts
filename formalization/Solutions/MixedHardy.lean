module
public import Solutions.MixedHardyPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A mixed Hardy inequality up to the singular endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MixedHardy
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U D E : ℝ → ℝ}
theorem bound (ha : 0 ≤ a) (hl : 0 ≤ l) (h₁ : z < 1) (hz : U z = 0)
    (h : ∀ x ∈ Ico z 1, HasDerivAt U (D x) x)
    (hd : ContinuousOn D (Ico z 1))
    (hu : IntegrableOn (fun x => expense a (U x)) (Ico z 1))
    (hi : IntegrableOn E (Ico z 1)) (he : ∀ x ∈ Ico z 1, ((1-x)*D x)^2 ≤ E x) :
    (2*l-4*a) * (∫ y in Ico z 1, expense a (U y)) ≤
      l^2*(∫ y in Ico z 1, E y) + (1-z) := by
  have ht : Tendsto (fun x : ℝ => x-z) (𝓝[<] 1) (𝓝 (1-z)) :=
    (continuous_id'.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto ((CutCost.left_int h₁ hu).const_mul (2*l-4*a))
    (((CutCost.left_int h₁ hi).const_mul (l^2)).add ht)
  filter_upwards [Ico_mem_nhdsLT h₁] with x hx
  have hs := outside_seg hx
  exact prefix_bound ha hl hx hz (fun _ hy => h _ (hs hy)) (hd.mono hs)
    (hi.mono_set (Ioc_subset_Icc_self.trans hs)) (fun _ hy => he _ (hs hy))

theorem optimize (ha : 0 ≤ a) (hr : 0 < r) (ht : 0 ≤ t) (hw : 0 ≤ x)
    (h : ∀ l : ℝ, 0 ≤ l → 0 ≤ 2*l-4*a → (2*l-4*a)*x ≤ l^2*t+r) :
    x^2 ≤ (r+4*a*x)*t := by
  rcases hw.eq_or_lt with he|hx
  · rw [← he,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact mul_nonneg hr.le ht
  have hp : 0 < r+4*a*x := by positivity
  have hl : 0 ≤ 2*((r+4*a*x)/x)-4*a := by
    rw [sub_nonneg,← mul_div_assoc,le_div_iff₀ hx]
    linarith only [hr,mul_nonneg ha hx.le]
  have he := h _ (div_nonneg hp.le hx.le) hl
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hx.ne',div_pow,div_mul_eq_mul_div,
    ← sub_le_iff_le_add,le_div_iff₀ (sq_pos_of_pos hx)] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

theorem joint (ha : 0 ≤ a) (h₁ : z < 1) (hz : U z = 0)
    (h : ∀ x ∈ Ico z 1, HasDerivAt U (D x) x)
    (hd : ContinuousOn D (Ico z 1))
    (hu : IntegrableOn (fun x => expense a (U x)) (Ico z 1))
    (hi : IntegrableOn E (Ico z 1)) (he : ∀ x ∈ Ico z 1, ((1-x)*D x)^2 ≤ E x)
    (hx : 0 ≤ x) (hx' : x ≤ ∫ y in Ico z 1, expense a (U y)) :
    x^2 ≤ (1-z+4*a*x) * ∫ y in Ico z 1, E y := by
  have ht := setIntegral_nonneg (μ := volume) measurableSet_Ico
    (fun y hy => (sq_nonneg _).trans (he y hy))
  exact optimize ha (sub_pos.mpr h₁) ht hx (fun l hl hc =>
    (mul_le_mul_of_nonneg_left hx' hc).trans (bound ha hl h₁ hz h hd hu hi he))

end MixedHardy

end PeriodicFronts
