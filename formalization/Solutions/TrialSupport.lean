module
public import Solutions.TrialBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A supporting line for the two mass constraints on the half open interval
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

def clipped (U : ℝ → ℝ) (l x : ℝ) := min l (1-x) * U x

structure Balances (d z : ℝ) (U : ℝ → ℝ) : Prop where
  level : z ∈ levels
  pos : ∀ x ∈ levels, 0 ≤ U x
  prior : IntegrableOn U (Ico 0 z)
  moment : IntegrableOn (fun x => (1-x)*U x) levels
  inner : (∫ x in Ico 0 z, U x) = scaledMass d
  outer : 2*(∫ x in Ico z 1, (1-x)*U x) = gap d

theorem split_levels {F : ℝ → ℝ} (hz : z ∈ levels) (hi : IntegrableOn F levels) :
    (∫ x in levels, F x) = (∫ x in Ico 0 z, F x) + ∫ x in Ico z 1, F x := by
  rw [levels,← Ico_union_Ico_eq_Ico hz.1 hz.2.le,setIntegral_union
    Ico_disjoint_Ico_same measurableSet_Ico (hi.mono_set (short hz))
    (hi.mono_set (Ico_subset_Ico_left hz.1))]

namespace Balances
variable {U : ℝ → ℝ} (h : Balances d z U)
include h

theorem integrable (hl : 0 ≤ l) : IntegrableOn (clipped U l) levels := by
  have hc : ContinuousOn (fun x : ℝ => min l (1-x)/(1-x)) levels :=
    (continuousOn_const.inf (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.sub continuousOn_id) (fun _ hx => (sub_pos.mpr hx.2).ne')
  have hg := (hc.aestronglyMeasurable measurableSet_Ico).mul h.moment.aestronglyMeasurable
  have hm : AEStronglyMeasurable (clipped U l) (volume.restrict levels) := by
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    simp only [Pi.mul_apply,clipped,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne']
  refine h.moment.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ clipped U l x from
    mul_nonneg (le_min hl (sub_nonneg.mpr hx.2.le)) (h.pos _ hx))]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (h.pos _ hx)

theorem support (hl : 0 ≤ l) :
    (∫ x in levels, clipped U l x) ≤ l*scaledMass d + gap d/2 := by
  have hi := h.integrable hl
  have he := setIntegral_mono_on (hi.mono_set (short h.level)) (h.prior.const_mul l)
    measurableSet_Ico fun _ hx => mul_le_mul_of_nonneg_right (min_le_left _ _) (h.pos _ (short h.level hx))
  have ho : Ico z 1 ⊆ levels := Ico_subset_Ico_left h.level.1
  have ht := setIntegral_mono_on (hi.mono_set ho) (h.moment.mono_set ho)
    measurableSet_Ico fun _ hx => mul_le_mul_of_nonneg_right (min_le_right _ _) (h.pos _ (ho hx))
  rw [integral_const_mul,h.inner] at he
  rw [split_levels h.level hi]
  linarith only [he,ht,h.outer]

theorem contact :
    (∫ x in levels, clipped U (1-z) x) = (1-z)*scaledMass d + gap d/2 := by
  have ha : EqOn (clipped U (1-z)) (fun x => (1-z)*U x) (Ico 0 z) :=
    fun _ hx => by rw [clipped,min_eq_left (sub_le_sub_left hx.2.le _)]
  have hb : EqOn (clipped U (1-z)) (fun x => (1-x)*U x) (Ico z 1) :=
    fun _ hx => by rw [clipped,min_eq_right (sub_le_sub_left hx.1 _)]
  rw [split_levels h.level (h.integrable (sub_nonneg.mpr h.level.2.le)),
    setIntegral_congr_fun measurableSet_Ico ha,setIntegral_congr_fun measurableSet_Ico hb,
    integral_const_mul,h.inner,← h.outer]
  ring

end Balances

end TrialFlow

end PeriodicFronts
