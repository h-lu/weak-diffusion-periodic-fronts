module
public import Solutions.TrialEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous primitives at moving endpoints, with allowance for negative crossings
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


theorem rescale (F : ℝ → ℝ) (l : ℝ) :
    (∫ x in (0:ℝ)..l, F x) = l * ∫ y in Icc (0:ℝ) 1, F (l*y) := by
  rcases eq_or_ne l 0 with h|h
  · simp [h]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left _ h,mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ h]

theorem scaled_mem (l : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : l*x ∈ uIcc 0 l := by
  rcases le_total 0 l with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg h hx.1,mul_le_of_le_one_right h hx.2⟩
  rw [uIcc_of_ge h]
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left hx.2 h,
    mul_nonpos_of_nonpos_of_nonneg h hx.1⟩

theorem cont_primitive {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {F : E → ℝ → ℝ} {L : E → ℝ} (hL : ContinuousOn L S)
    (hc : ContinuousOn (fun u : E × ℝ => F u.1 (L u.1*u.2)) (S ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun e => ∫ x in (0:ℝ)..L e, F e x) S := by
  refine (hL.mul (cont_interval (F := fun e y => F e (L e*y)) zero_le_one hc)).congr ?_
  exact fun e _ => rescale _ _

theorem param_primitive {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {I : Set ℝ} {F : E → ℝ → ℝ} {L : E → ℝ} (hL : ContinuousOn L S)
    (hm : ∀ e ∈ S, uIcc 0 (L e) ⊆ I)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) :
    ContinuousOn (fun e => ∫ x in (0:ℝ)..L e, F e x) S := by
  apply cont_primitive hL
  exact hc.comp (continuous_fst.continuousOn.prodMk
    ((hL.comp (s := S ×ˢ Icc (0:ℝ) 1) continuous_fst.continuousOn
      fun _ h => h.1).mul continuous_snd.continuousOn))
      fun u h => ⟨h.1,hm _ h.1 (scaled_mem _ h.2)⟩

theorem primitive_incr {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ico 0 b)) (hp : ∀ x ∈ Ico 0 b, 0 < F x) :
    StrictMonoOn (fun l => ∫ x in (0:ℝ)..l, F x) (Ico 0 b) := by
  intro l hl r hr h
  have h₁ : Icc 0 l ⊆ Ico 0 b := fun _ hx => ⟨hx.1,hx.2.trans_lt hl.2⟩
  have h₂ : Icc l r ⊆ Ico 0 b := fun _ hx => ⟨hl.1.trans hx.1,hx.2.trans_lt hr.2⟩
  have ha := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono h₁).intervalIntegrable_of_Icc hl.1)
    ((hc.mono h₂).intervalIntegrable_of_Icc h.le (μ := volume))
  have he := intervalIntegral.integral_pos h (hc.mono h₂)
    (fun _ hx => (hp _ (h₂ (Ioc_subset_Icc_self hx))).le) ⟨r,right_mem_Icc.mpr h.le,hp r hr⟩
  exact (lt_add_of_pos_right _ he).trans_eq ha

theorem primitive_deriv {F : ℝ → ℝ} (hc : ContinuousOn F (Ico 0 b))
    (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun l => ∫ y in (0:ℝ)..l, F y) (F x) x := by
  have hh : Icc 0 x ⊆ Ico 0 b := fun _ h => ⟨h.1,h.2.trans_lt hx.2⟩
  have hi := (hc.mono hh).intervalIntegrable_of_Icc hx.1.le (μ := volume)
  have hn := mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx) (hc.continuousAt hn)

end TrialFlow

end PeriodicFronts
