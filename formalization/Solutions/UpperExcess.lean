module
public import Solutions.UpperSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The trial mass at the actual pressure exceeds the tail mass by at most a half length
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem monotone_low : MonotoneOn (low f) levels := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right (add_le_add_left (hf.1.2.1 hx hy hxy) _) Cubic.width_pos.le

theorem actual_floor (hx : x ∈ levels) :
    (1-x)^2 * low f x ≤ actualMass f (1-x) := by
  have hu : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  have he := setIntegral_mono_on ((Ceiling.tail_weight hx).1.mul_const (low f x))
    ((low_int hf).mono_set hu) measurableSet_Ico (fun _ hy =>
      mul_le_mul_of_nonneg_left (monotone_low hf hx (hu hy) hy.1) (sub_nonneg.mpr hy.2.le))
  rw [integral_mul_const,(Ceiling.tail_weight hx).2] at he
  rw [actual_level _ hx]
  linarith only [he]

include hw

theorem shell_excess (hx : x ∈ levels) (hp : 0 < p) :
    p * (mass f w p (1-x) - (1-x)^2 * velocity f w x p) ≤ (1-x)/2 := by
  have hu : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  have hi := (weight_int hf hw hp).mono_set hu
  obtain ⟨hw',he⟩ := Ceiling.tail_weight hx
  have hj := hw'.mul_const (velocity f w x p)
  have ha := integrableOn_const (μ := volume) (s := Ico x 1)
    (C := (1:ℝ)) measure_Ico_lt_top.ne
  have hb := hw'.const_mul (1/(1-x))
  have hh := setIntegral_mono_on ((hi.sub hj).const_mul (2*p))
    (ha.sub hb) measurableSet_Ico (fun _ hy => weighted_increment hf hw hx (hu hy) hy.1 hp)
  simp only [Pi.sub_apply] at hh
  rw [integral_const_mul,integral_sub hi hj,integral_mul_const,he,integral_sub ha hb,
    integral_const_mul,he,setIntegral_const,volume_real_Ico,smul_eq_mul,
    max_eq_left (sub_nonneg.mpr hx.2.le)] at hh
  have ht : 1/(1-x)*((1-x)^2/2) = (1-x)/2 := by
    have := sub_pos.mpr hx.2
    field_simp
  rw [ht] at hh
  rw [mass_level _ _ _ (levels_open hx)]
  linarith only [hh]

theorem actual_excess (hx : x ∈ levels) :
    let p := press f w x
    p * (mass f w p (1-x) - actualMass f (1-x)) ≤ (1-x)/2 := by
  have hp := press_pos hf hw hx
  have he := shell_excess hf hw hx hp
  rw [recover_low hf hw hx] at he
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (actual_floor hf hx) _) hp.le).trans he

end UpperPrice

end PeriodicFronts
