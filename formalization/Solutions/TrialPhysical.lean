module
public import Solutions.TrialCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two physical mass identities in pressure and displacement units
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


def actualMass (f : Shape) (l : ℝ) := 2 * ∫ x in Ioo 0 l, x * low f (1-x)
def scaledMass (d : ℝ) := |d| / width

theorem scaled_pos (hn : Near d) : 0 < scaledMass d :=
  div_pos (abs_pos.mpr (Reset.near_size hn).1.ne) width_pos

theorem reflect (H : ℝ → ℝ) (hl : 0 ≤ l) :
    (∫ x in Ioo 0 l, x * H (1-x)) = ∫ y in Ico (1-l) 1, (1-y)*H y := by
  have hu := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := l)
    (fun y => (1-y)*H y) 1
  simp only [sub_sub_cancel,sub_zero,intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_of_le (show 1-l ≤ 1 by exact sub_le_self _ hl)] at hu
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_Ico_eq_integral_Ioc,hu]

theorem strip_of_level (hx : x ∈ levels) : 1-x ∈ Ioo (0:ℝ) 2 :=
  ⟨sub_pos.mpr hx.2,by linarith only [hx.1]⟩

theorem mass_level (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hz : z ∈ openLevels) :
    mass f w p (1-z) = 2 * ∫ x in Ico z 1, (1-x)*velocity f w x p := by
  have ha : 1-z ∈ strip := ⟨sub_nonneg.mpr hz.2.le,by linarith only [hz.1]⟩
  rw [mass_eq _ _ _ ha,reflect (fun x => velocity f w x p) ha.1,sub_sub_cancel]

theorem actual_level (f : Shape) (hz : z ∈ levels) :
    actualMass f (1-z) = 2 * ∫ x in Ico z 1, (1-x)*low f x := by
  rw [actualMass,reflect (low f) (sub_nonneg.mpr hz.2.le),sub_sub_cancel]

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem low_cont : ContinuousOn (low f) levels := (hf.vel_cont sLow).div_const _

theorem low_int : IntegrableOn (fun y => (1-y)*low f y) levels := by
  simp only [low,← mul_div_assoc]
  exact (hf.vel_integrable sLow).div_const _

theorem actual_inside : (∫ x in Ico 0 (f.z sLow), low f x) = scaledMass d := by
  simp only [low,integral_div,scaledMass]
  exact congrArg (· / width) (hf.crossing low_band)

theorem actual_outside : actualMass f (1-f.z sLow) = gap d := by
  rw [actual_level _ (hf.level low_band)]
  simp only [low,← mul_div_assoc,integral_div,gap,hf.outside_eq low_band]
  rfl

theorem actual_order (hz : z ∈ Ico (f.z sLow) 1) : actualMass f (1-z) ≤ gap d := by
  have hx : z ∈ levels := ⟨(hf.level low_band).1.trans hz.1,hz.2⟩
  rw [← actual_outside hf,actual_level _ (hf.level low_band),actual_level _ hx]
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left (hf.level low_band).1
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply setIntegral_mono_set ((low_int hf).mono_set hi) _ (Ico_subset_Ico_left hz.1).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x h
  exact mul_nonneg (sub_nonneg.mpr h.2.le) (div_pos (hf.vel_pos low_band (hi h)) width_pos).le

include hw

theorem press_cont : ContinuousOn (press f w) levels :=
  continuousOn_const.mul (Reset.mean_spatial hf hw)

theorem press_bracket {a b : ℝ}
    (h : ∀ s ∈ band, ∀ y ∈ levels, f.P s y ∈ Icc a b) (hx : x ∈ levels) :
    press f w x ∈ Icc (width*a) (width*b) := by
  have hl := avg_le hf hw continuousOn_const (hf.P_cont hx) fun s hs => (h s hs x hx).1
  have hr := avg_le hf hw (hf.P_cont hx) continuousOn_const fun s hs => (h s hs x hx).2
  rw [avg_const hf hw] at hl hr
  exact ⟨mul_le_mul_of_nonneg_left hl width_pos.le,mul_le_mul_of_nonneg_left hr width_pos.le⟩

theorem bracket : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ y ∈ levels, press f w y ∈ Icc a b := by
  obtain ⟨a,b,ha,hb,h⟩ := Reset.pressure_limits hf
  exact ⟨_,_,mul_pos width_pos ha,mul_pos width_pos hb,
    fun _ hy => press_bracket hf hw h hy⟩

end TrialFlow

end PeriodicFronts
