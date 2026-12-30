module
public import Solutions.EndLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The interior trial integral in the distance coordinate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem reciprocal_int (hz : z ∈ levels) :
    IntegrableOn (fun x => 1/B x) (Ico 0 z) :=
  (((continuousOn_const.div B_cont.continuousOn
    (fun _ hx => (B_pos (levels_open hx)).ne')).mono
      (short_closed hz)).integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem reciprocal_eq (hz : z ∈ levels) :
    (∫ x in Ico 0 z, 1/B x) = distance z := by
  rw [distance,anchored,intervalIntegral.integral_of_le hz.1,integral_Ico_eq_integral_Ioc]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem velocity_window (hp : 0 < p) (hx : x ∈ levels) :
    p * velocity f w x p ≤ 1 / B x ∧
    1 / B x ≤ p * velocity f w x p + p * Sweep.reach f := by
  have hv := vel_bounds hf hw (levels_open hx) hp
  have he : p * (1/(p*B x)) = 1/B x := by
    have hb := B_pos (levels_open hx)
    field_simp
  exact ⟨(mul_le_mul_of_nonneg_left hv.2 hp.le).trans_eq he,
    by rw [← he,← mul_add]; exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hv.1) hp.le⟩

theorem content_window (hp : 0 < p) (hz : z ∈ levels) :
    p * content f w p z ≤ distance z ∧
    distance z ≤ p * content f w p z + z * (p * Sweep.reach f) := by
  have hi := (vel_int hf hw hp hz).const_mul p
  have hj : IntegrableOn (fun _ => p*Sweep.reach f) (Ico 0 z) :=
    integrableOn_const measure_Ico_lt_top.ne
  have hl := setIntegral_mono_on hi (reciprocal_int hz) measurableSet_Ico
    (fun _ hx => (velocity_window hf hw hp (short_closed hz (Ico_subset_Icc_self hx))).1)
  have hu := setIntegral_mono_on (reciprocal_int hz) (hi.add hj) measurableSet_Ico
    (fun _ hx => (velocity_window hf hw hp (short_closed hz (Ico_subset_Icc_self hx))).2)
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul,reciprocal_eq hz] at hl
  rw [integral_add hi hj,integral_const_mul,reciprocal_eq hz,setIntegral_const,
    Real.volume_real_Ico_of_le hz.1,sub_zero,smul_eq_mul] at hu
  rw [content_pos_side _ _ _ hz.1]
  exact ⟨hl,hu⟩

end EndGap

end PeriodicFronts
