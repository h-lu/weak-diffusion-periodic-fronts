module
public import Solutions.MixedHardyPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint first and second moments on a compact exterior subinterval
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
theorem prefix_bound (ha : 0 ≤ a) (hl : 0 ≤ l) (hx : x ∈ Ico z 1) (hz : U z = 0)
    (h : ∀ t ∈ Icc z x, HasDerivAt U (D t) t) (hd : ContinuousOn D (Icc z x))
    (hi : IntegrableOn E (Ioc z x)) (he : ∀ t ∈ Icc z x, ((1-t)*D t)^2 ≤ E t) :
    (2*l-4*a) * (∫ y in Ioc z x, expense a (U y)) ≤
      l^2*(∫ y in Ioc z x, E y) + (x-z) := by
  have hu : ContinuousOn U (Icc z x) := fun _ ht => (h _ ht).continuousAt.continuousWithinAt
  have hu₁ : IntegrableOn (fun y => |U y|) (Ioc z x) :=
    (hu.abs.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hu₂ : IntegrableOn (fun y => U y^2) (Ioc z x) :=
    ((hu.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hf : IntegrableOn (flux U D) (Ioc z x) :=
    ((flux_cont hu hd).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg : IntegrableOn (fun y => (1-y)*|D y|) (Ioc z x) :=
    (((continuousOn_const.sub continuousOn_id).mul hd.abs).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hh : IntegrableOn (fun y => expense a (U y)) (Ioc z x) :=
    hu₁.add (hu₂.const_mul _)
  have hl' : IntegrableOn (fun y => a*(U y^2 + flux U D y)) (Ioc z x) := (hu₂.add hf).const_mul a
  have hi₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc z x) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hi₂ : IntegrableOn (fun y => l^2*E y + 1) (Ioc z x) := (hi.const_mul (l^2)).add hi₁
  have hi₃ := hh.const_mul (4*a)
  have hi₄ := setIntegral_mono_on ((hg.add hl').const_mul (2*l)) (hi₂.add hi₃)
    measurableSet_Ioc (fun y hy => point ha hl (hy.2.trans hx.2.le)
      (he y (Ioc_subset_Icc_self hy)))
  simp only [Pi.add_apply] at hi₄
  rw [integral_const_mul,integral_add hg hl',integral_const_mul,integral_add hu₂ hf,
    integral_add hi₂ hi₃,integral_add (hi.const_mul _) hi₁,integral_const_mul,
    integral_const_mul,setIntegral_const,Real.volume_real_Ioc_of_le hx.1,smul_eq_mul] at hi₄
  have hs := CutCost.prefix_deviation hx h hd
  simp only [hz,sub_zero] at hs
  have ht : (∫ y in Ioc z x, expense a (U y)) =
      (∫ y in Ioc z x, |U y|) + a * (∫ y in Ioc z x, U y^2) := by
    rw [← integral_const_mul,← integral_add hu₁ (hu₂.const_mul a)]
    rfl
  have hj := mul_le_mul_of_nonneg_left hs (mul_nonneg two_pos.le hl)
  have hk := mul_nonneg (mul_nonneg hl ha) (flux_sign hx hz h hd)
  rw [ht] at hi₄ ⊢
  linarith only [hj,hk,hi₄]

end MixedHardy

end PeriodicFronts
