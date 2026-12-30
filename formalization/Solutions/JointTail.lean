module
public import Solutions.JointCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cumulative exterior density and its exact value at the crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def tail (f : Shape) (x : ℝ) :=
  (∫ y in levels, density f y) - ∫ y in (0:ℝ)..x, density f y

theorem linear_integral (hx : x ∈ levels) :
    (∫ y in Ico x 1, (1-y)) = (1-x)^2/2 := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.2.le,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,
    smul_eq_mul]
  ring

theorem linear_int : IntegrableOn (fun y : ℝ => 1-y) levels :=
  ((continuous_const.sub continuous_id').continuousOn.integrableOn_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Ico_subset_Icc_self

variable (hf : f.Valid d)
include hf

theorem density_cont : ContinuousOn (density f) levels :=
  (continuousOn_const.sub continuousOn_id).mul ((low_cont hf).add continuousOn_const)

theorem density_int : IntegrableOn (density f) levels := by
  unfold density
  simp only [mul_add]
  exact (low_int hf).add (linear_int.mul_const _)

theorem tail_eq (hx : x ∈ levels) : tail f x = ∫ y in Ico x 1, density f y := by
  rw [tail,split_levels hx (density_int hf),intervalIntegral.integral_of_le hx.1,
    ← integral_Ico_eq_integral_Ioc,add_sub_cancel_left]

theorem tail_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (tail f) (-density f x) x :=
  (primitive_deriv (density_cont hf) hx).const_sub _

theorem tail_value (hx : x ∈ levels) :
    2 * tail f x = actualMass f (1-x) + tariff f * (1-x)^2 := by
  have hi : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  rw [tail_eq hf hx,actual_level f hx]
  unfold density
  simp only [mul_add]
  rw [integral_add ((low_int hf).mono_set hi) ((linear_int.mono_set hi).mul_const _),
    integral_mul_const,linear_integral hx]
  ring

theorem tail_crossing :
    2 * tail f (f.z sLow) = gap d + tariff f * (1-f.z sLow)^2 := by
  rw [tail_value hf (hf.level low_band),actual_outside hf]

theorem tail_bounds (hx : x ∈ Ico (f.z sLow) 1)
    (h : ∀ y ∈ Ico (f.z sLow) 1, density f y ≤ C) :
    tail f x ∈ Icc 0 (C*(1-x)) := by
  have hu := outer_mem hf hx
  rw [tail_eq hf hu]
  have hi : Ico x 1 ⊆ levels := Ico_subset_Ico_left hu.1
  have he := setIntegral_mono_on ((density_int hf).mono_set hi)
    (integrableOn_const (C := C) measure_Ico_lt_top.ne) measurableSet_Ico
    (fun _ hy => h _ (Ico_subset_Ico_left hx.1 hy))
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,max_eq_left (sub_nonneg.mpr hx.2.le),
    mul_comm] at he
  exact ⟨setIntegral_nonneg measurableSet_Ico (fun _ hy => (density_pos hf (hi hy)).le),he⟩

end JointMass

end PeriodicFronts
