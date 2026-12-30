module
public import Solutions.TrialContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ordering both mass constraints by the range of the actual pressure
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


theorem short (hz : z ∈ levels) : Ico 0 z ⊆ levels :=
  fun _ h => ⟨h.1,h.2.trans hz.2⟩

variable (hf : f.Valid d)
include hf

theorem low_short (hz : z ∈ levels) : IntegrableOn (low f) (Ico 0 z) :=
  ((low_cont hf).mono (show Icc 0 z ⊆ levels from
    fun _ h => ⟨h.1,h.2.trans_lt hz.2⟩)).integrableOn_compact isCompact_Icc |>.mono_set
      Ico_subset_Icc_self

variable (hw : Speed w)
include hw

theorem weight_bound (hp : 0 < p) (hx : x ∈ levels) :
    (1-x)*velocity f w x p ≤ 1/p := by
  have hh := velocity_pos hf hw (levels_open hx) hp
  refine (mul_le_mul_of_nonneg_right (Green.B_lower hx) hh.le).trans ?_
  rw [velocity,mul_div_cancel₀ _ (B_pos (levels_open hx)).ne']
  exact (inv_bounds hf hw (B_mem (levels_open hx)) hp).2

theorem weight_int (hp : 0 < p) :
    IntegrableOn (fun x => (1-x)*velocity f w x p) levels := by
  have hc : ContinuousOn (fun x => (1-x)*velocity f w x p) levels :=
    (continuousOn_const.sub continuousOn_id).mul (vel_cont hf hw hp)
  refine (integrableOn_const (C := 1/p) measure_Ico_lt_top.ne).mono'
    (hc.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le)
    (velocity_pos hf hw (levels_open hx) hp).le)]
  exact weight_bound hf hw hp hx

theorem compare_low (hn : Near d) (hp : 0 < p) (h : ∀ y ∈ levels, p ≤ press f w y) :
    f.z sLow ≤ cross f w (gap d) p ∧ scaledMass d ≤ amount f w (gap d) p := by
  have hz := hf.level low_band
  have h₁ (x : ℝ) (hx : x ∈ levels) : low f x ≤ velocity f w x p := by
    rw [← recover_low hf hw hx]
    exact (velocity_anti hf hw (levels_open hx)).antitoneOn hp (press_pos hf hw hx) (h _ hx)
  have ht : gap d ≤ mass f w p (1-f.z sLow) := by
    rw [mass_level _ _ _ (levels_open hz),← actual_outside hf,actual_level _ hz]
    have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on ((low_int hf).mono_set hi)
      ((weight_int hf hw hp).mono_set hi) measurableSet_Ico fun _ hx =>
        mul_le_mul_of_nonneg_left (h₁ _ (hi hx)) (sub_nonneg.mpr hx.2.le)) two_pos.le
  have ha : f.z sLow ≤ cross f w (gap d) p := by
    apply (le_sub_comm).mpr
    exact ((mass_inc hf hw hp).le_iff_le (length_mem hf hw hp hn.1)
      (Ioo_subset_Ico_self (strip_of_level hz))).mp ((solve_mass hf hw hp hn.1).2.trans_le ht)
  refine ⟨ha,le_trans ?_ ((content_inc hf hw hp).monotoneOn (levels_open hz)
    (cross_mem hf hw hn.1 hp) ha)⟩
  rw [content_pos_side _ _ _ hz.1,← actual_inside hf]
  exact setIntegral_mono_on (low_short hf hz) (vel_int hf hw hp hz) measurableSet_Ico
    (fun _ hx => h₁ _ (short hz hx))

theorem compare_high (hn : Near d) (hp : 0 < p) (h : ∀ y ∈ levels, press f w y ≤ p) :
    cross f w (gap d) p ≤ f.z sLow ∧ amount f w (gap d) p ≤ scaledMass d := by
  have hz := hf.level low_band
  have h₁ (x : ℝ) (hx : x ∈ levels) : velocity f w x p ≤ low f x := by
    rw [← recover_low hf hw hx]
    exact (velocity_anti hf hw (levels_open hx)).antitoneOn (press_pos hf hw hx) hp (h _ hx)
  have ht : mass f w p (1-f.z sLow) ≤ gap d := by
    rw [mass_level _ _ _ (levels_open hz),← actual_outside hf,actual_level _ hz]
    have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on ((weight_int hf hw hp).mono_set hi)
      ((low_int hf).mono_set hi) measurableSet_Ico fun _ hx =>
        mul_le_mul_of_nonneg_left (h₁ _ (hi hx)) (sub_nonneg.mpr hx.2.le)) two_pos.le
  have ha : cross f w (gap d) p ≤ f.z sLow := by
    apply (sub_le_comm).mpr
    exact ((mass_inc hf hw hp).le_iff_le (Ioo_subset_Ico_self (strip_of_level hz))
      (length_mem hf hw hp hn.1)).mp (ht.trans_eq (solve_mass hf hw hp hn.1).2.symm)
  refine ⟨ha,le_trans ((content_inc hf hw hp).monotoneOn
    (cross_mem hf hw hn.1 hp) (levels_open hz) ha) ?_⟩
  rw [content_pos_side _ _ _ hz.1,← actual_inside hf]
  exact setIntegral_mono_on (vel_int hf hw hp hz) (low_short hf hz) measurableSet_Ico
    (fun _ hx => h₁ _ (short hz hx))

end TrialFlow

end PeriodicFronts
