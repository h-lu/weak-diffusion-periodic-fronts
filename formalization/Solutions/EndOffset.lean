module
public import Solutions.EndPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrability of the transform and the projected pressure deficit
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem offset_cont (hp : 0 < p) : ContinuousOn (offset f w p) levels :=
  (continuousOn_const.div (continuousOn_const.add (press_cont hf hw))
    (fun _ hx => (add_pos hp (press_pos hf hw hx)).ne')).sub continuousOn_const

theorem offset_le (hp : 0 < p) (hx : x ∈ levels) : |offset f w p x| ≤ p :=
  bounded_diff (tilt_bounds hp (press_pos hf hw hx))
    (tilt_bounds hp (press_pos hf hw (hf.level low_band)))

theorem offset_int (hp : 0 < p) :
    IntegrableOn (offset f w p) (Ico (f.z sLow) 1) :=
  bounded_int ((offset_cont hf hw hp).mono (fun _ hx => outer_mem hf hx))
    (fun _ hx => offset_le hf hw hp (outer_mem hf hx))

theorem offset_sq_int (hp : 0 < p) :
    IntegrableOn (fun x => offset f w p x ^ 2) (Ico (f.z sLow) 1) :=
  bounded_int (C := p^2) (((offset_cont hf hw hp).pow 2).mono (fun _ hx => outer_mem hf hx))
    (fun _ hx => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (offset_le hf hw hp (outer_mem hf hx)) 2)

theorem cost_int (hp : 0 < p) :
    IntegrableOn (fun x => cost (offset f w p x)) (Ico (f.z sLow) 1) :=
  ((offset_int hf hw hp).abs.const_mul 4).add ((offset_sq_int hf hw hp).const_mul 80)

theorem cost_value (hp : 0 < p) :
    (∫ x in Ico (f.z sLow) 1, cost (offset f w p x)) =
      4 * (∫ x in Ico (f.z sLow) 1, |offset f w p x|) +
      80 * (∫ x in Ico (f.z sLow) 1, offset f w p x^2) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((offset_int hf hw hp).abs.const_mul 4) ((offset_sq_int hf hw hp).const_mul 80)]
  rfl

omit hf hw in
theorem Regime.integral_deficit (h : Regime d f w)
    (hne : project d f w ≠ center d f w) :
    let P := project d f w
    P * gap d * |P-center d f w| ≤
      2 * ∫ x in Ico (f.z sLow) 1, cost (offset f w P x) := by
  have hp := project_pos h.valid h.speed
  have hz := h.valid.level low_band
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hj := (((low_int h.valid).mono_set hi).sub
    ((weight_int h.valid h.speed hp).mono_set hi)).const_mul
      (orientation (project d f w) (center d f w))
  have he := setIntegral_mono_on (hj.const_mul (project d f w ^ 2))
    (cost_int h.valid h.speed hp) measurableSet_Ico (fun _ hx => h.point hne (hi hx))
  simp only [Pi.sub_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_sub ((low_int h.valid).mono_set hi)
    ((weight_int h.valid h.speed hp).mono_set hi)] at he
  have hd := mul_le_mul_of_nonneg_left (deficit h.near h.valid h.speed hne) hp.le
  dsimp only at hd ⊢
  rw [← actual_outside h.valid,actual_level _ hz] at hd ⊢
  rw [mass_level _ _ _ (levels_open hz)] at hd
  linarith only [he,hd]

end EndGap

end PeriodicFronts
