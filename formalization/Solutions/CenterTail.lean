module
public import Solutions.CenterAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Remaining mass of the pressure weight and its decay at the right endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def survival (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  1 - ∫ y in (0:ℝ)..x, weight d f w y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem survival_eq (hx : x ∈ Icc (0:ℝ) 1) :
    survival d f w x = ∫ y in Ico x 1, weight d f w y := by
  have h := weight_one hn hf hw
  rw [levels,ico_split hx.1 hx.2 (weight_int hn hf hw)] at h
  rw [survival,intervalIntegral.integral_of_le hx.1,← integral_Ico_eq_integral_Ioc]
  linarith only [h]

theorem survival_cont : ContinuousOn (survival d f w) (Icc (0:ℝ) 1) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hi := interval_levels (weight_int hn hf hw) h₀ (right_mem_Icc.mpr zero_le_one)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  exact continuousOn_const.sub hc

theorem survival_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (survival d f w) (-weight d f w x) x :=
  (primitive_deriv (weight_cont hn hf hw) hx).const_sub 1

theorem survival_bound (h : ∀ y ∈ levels, |weight d f w y| ≤ C)
    (hx : x ∈ Icc (0:ℝ) 1) : survival d f w x ∈ Icc 0 (C*(1-x)) := by
  have hh : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  rw [survival_eq hn hf hw hx]
  have he := setIntegral_mono_on ((weight_int hn hf hw).mono_set hh)
    (integrableOn_const (C := C) measure_Ico_lt_top.ne) measurableSet_Ico
    (fun y hy => (le_abs_self _).trans (h y (hh hy)))
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,
    max_eq_left (sub_nonneg.mpr hx.2),mul_comm] at he
  exact ⟨setIntegral_nonneg measurableSet_Ico (fun _ hy => (weight_pos hn hf hw (hh hy)).le),he⟩

theorem survival_decay :
    ∃ C, 0 < C ∧ ∀ x ∈ levels, |survival d f w x| ≤ C*(1-x) := by
  obtain ⟨C,hC,h⟩ := weight_bounded hn hf hw
  refine ⟨C,hC,fun _ hx => ?_⟩
  have he := survival_bound hn hf hw h (Ico_subset_Icc_self hx)
  exact (abs_of_nonneg he.1).trans_le he.2

end CenterLaw

end PeriodicFronts
