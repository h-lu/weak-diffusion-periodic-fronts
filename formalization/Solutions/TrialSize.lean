module
public import Solutions.TrialSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds for the weighted density including the open end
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


def bound (d a : ℝ) := (1/a) / floorWidth d a

theorem bound_pos (hn : Near d) (ha : 0 < a) : 0 < bound d a :=
  div_pos (one_div_pos.mpr ha) (floor_pos hn ha)

theorem bounded_diff {x y : ℝ} (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) : |x-y| ≤ b :=
  abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem integrand_bound (ha : 0 < a) (hl : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hy : y ∈ levels) : |integrand d f w y p| ≤ bound d a := by
  have he := ha.trans_le hp
  have hu : (1-y)*velocity f w y p ∈ Icc 0 (1/a) :=
    ⟨mul_nonneg (sub_nonneg.mpr hy.2.le) (velocity_pos hf hw (levels_open hy) he).le,
      (weight_bound hf hw he hy).trans (one_div_le_one_div_of_le ha hp)⟩
  rw [integrand,factor_eq hn hf hw he hy,div_mul_eq_mul_div,mul_sub,abs_div,
    abs_of_pos (span_pos d f w p hy)]
  exact div_le_div₀ (one_div_pos.mpr ha).le
    (bounded_diff hu (low_weight hf hw ha hl hy)) (floor_pos hn ha) (span_lower hn hf hw ha hl hp hy.2.le)

theorem energy_bound (ha : 0 < a) (hb : 0 < b) (h : ∀ y ∈ levels, press f w y ∈ Icc a b)
    (hy : y ∈ levels) :
    |(trial d f w).energy y| ≤ bound d a * |press f w y - center d f w| := by
  rw [energy_eq,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun p hp => ?_
  rw [Real.norm_eq_abs]
  exact integrand_bound hn hf hw ha (fun _ hx => (h _ hx).1)
    (uIcc_subset_Icc (center_in hn hf hw ha hb h).1 (h _ hy) (uIoc_subset_uIcc hp)).1 hy

theorem energy_upper (ha : 0 < a) (hb : 0 < b) (h : ∀ y ∈ levels, press f w y ∈ Icc a b)
    (hy : y ∈ levels) :
    |(trial d f w).energy y| ≤ bound d a * b :=
  (energy_bound hn hf hw ha hb h hy).trans (mul_le_mul_of_nonneg_left
    (bounded_diff ⟨(press_pos hf hw hy).le,(h _ hy).2⟩
      ⟨(center_pos hn hf hw).le,(center_in hn hf hw ha hb h).1.2⟩) (bound_pos hn ha).le)

theorem energy_int : IntegrableOn (trial d f w).energy levels := by
  obtain ⟨a,b,ha,hb,h⟩ := bracket hf hw
  refine (integrableOn_const (C := bound d a * b) measure_Ico_lt_top.ne).mono'
    ((energy_cont hn hf hw).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
  rw [Real.norm_eq_abs]
  exact energy_upper hn hf hw ha hb h hy

theorem H_upper (ha : 0 < a) (hb : 0 < b) (h : ∀ y ∈ levels, press f w y ∈ Icc a b) :
    (trial d f w).H ≤ bound d a * b := by
  have hi := setIntegral_mono_on (energy_int hn hf hw)
    (integrableOn_const (C := bound d a*b) measure_Ico_lt_top.ne) measurableSet_Ico
    (fun _ hy => (le_abs_self _).trans (energy_upper hn hf hw ha hb h hy))
  rw [setIntegral_const,levels,volume_real_Ico,smul_eq_mul,sub_zero,max_eq_left zero_le_one,
    one_mul] at hi
  exact hi

end TrialFlow

end PeriodicFronts
