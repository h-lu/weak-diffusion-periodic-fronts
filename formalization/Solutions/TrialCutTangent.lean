module
public import Solutions.TrialCutTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison with every competing width by splitting the clipped integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cut_tangent {U : ℝ → ℝ} (hU : ∀ x ∈ levels, 0 ≤ U x)
    (hm : IntegrableOn (fun x => (1-x)*U x) levels)
    (hi : ∀ l > 0, IntegrableOn (cut U l) levels)
    (hl : 0 < l) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ∈ Icc a b)
    (h₁ : ∀ x ∈ Ico a c, x ≤ 1-r) (h₂ : ∀ x ∈ Ico c b, 1-r ≤ x) :
    (∫ x in Ico a b, cut U l x) ≤ (∫ x in Ico a b, cut U r x) +
      (1/l - 1/r)*(∫ x in Ico c b, (1-x)*U x) := by
  have hs : Ico a b ⊆ levels := Ico_subset_Ico ha hb
  have hs₁ : Ico a c ⊆ levels := Ico_subset_Ico ha (hc.2.trans hb)
  have hs₂ : Ico c b ⊆ levels := Ico_subset_Ico (ha.trans hc.1) hb
  have ht := hi _ hl
  have hu := hi _ hr
  have hleft : (∫ x in Ico a c, cut U l x) ≤ ∫ x in Ico a c, cut U r x := by
    refine setIntegral_mono_on (ht.mono_set hs₁) (hu.mono_set hs₁) measurableSet_Ico ?_
    intro x hx
    rw [cut,cut,cut_left hr (h₁ _ hx)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hU _ (hs₁ hx))
  have hright : (∫ x in Ico c b, cut U l x) ≤
      (∫ x in Ico c b, cut U r x) + (1/l - 1/r)*(∫ x in Ico c b, (1-x)*U x) := by
    rw [← integral_const_mul,← integral_add (hu.mono_set hs₂)
      ((hm.mono_set hs₂).const_mul _)]
    refine setIntegral_mono_on (ht.mono_set hs₂)
      ((hu.mono_set hs₂).add ((hm.mono_set hs₂).const_mul _)) measurableSet_Ico ?_
    intro x hx
    simp only [Pi.add_apply,cut,cut_right hr (h₂ _ hx)]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (hU _ (hs₂ hx))).trans
    exact le_of_eq (by ring)
  rw [ico_split hc.1 hc.2 (ht.mono_set hs),ico_split hc.1 hc.2 (hu.mono_set hs),add_assoc]
  exact add_le_add hleft hright

end TrialFlow

end PeriodicFronts
