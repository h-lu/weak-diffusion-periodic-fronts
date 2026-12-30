module
public import Solutions.LowerShiftPoint
public import Solutions.LowerAmount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The saturating bound for the mean absolute change of the root
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow Radial Moving UpperPrice
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def spread (f : Shape) (w : ℝ → ℝ) (b p : ℝ) :=
  ∫ x in Ico (f.z sLow) 1, |offset f w b p x|

theorem spread_nonneg (f : Shape) (w : ℝ → ℝ) (b p : ℝ) : 0 ≤ spread f w b p :=
  integral_nonneg (fun _ => abs_nonneg _)

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem offset_tangent (hp : 0 < p) (hpq : p ≤ q) (hl : press f w (f.z sLow) ≤ p) (hb' : 0 ≤ b) (a : ℝ) :
    (4*p/3+a)^2 * ((3/4)*((1+f.z sLow) * deficit d f w p q)) ≤
      2 * (length f * a^2 + (4*p/3) * spread f w b p) := by
  have hz := hf.level low_band
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hv := ((weight_int hf hw (hp.trans_le hpq)).mono_set hi).const_mul q
  have hu := ((low_int hf).mono_set hi).const_mul p
  have ha := integrableOn_const (μ := volume) (s := Ico (f.z sLow) 1)
    (C := a^2) measure_Ico_lt_top.ne
  have hb := (offset_int hf hw b p).abs.const_mul (4*p/3)
  have he := setIntegral_mono_on ((((hv.sub hu).const_mul (1+f.z sLow)).const_mul (3/4)).const_mul ((4*p/3+a)^2))
    (ha.add hb) measurableSet_Ico (fun x hx =>
      (mul_le_mul_of_nonneg_left
        (show 3/4 * _ ≤ fraction (4*p/3) |offset f w b p x| from by
          simp only [Pi.sub_apply]
          linarith only [shift_point hf hw hx hp hpq hl hb'])
        (sq_nonneg (4*p/3+a))).trans (fraction_tangent (by positivity) (abs_nonneg _)))
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_sub hv hu,integral_const_mul,
    integral_const_mul,integral_add ha hb,setIntegral_const,integral_const_mul,volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hz.2.le),smul_eq_mul] at he
  rw [deficit,length,spread,← actual_outside hf,actual_level f hz,
    mass_level _ _ _ (levels_open hz)]
  linarith only [he]


theorem saturation (hp : 0 < p) (hpq : p ≤ q)
    (hl : press f w (f.z sLow) ≤ p) (hb : 0 ≤ b) :
    (4*p/3*length f+spread f w b p)*(3/4*((1+f.z sLow)*deficit d f w p q)) ≤
    2*length f*spread f w b p :=
  optimize (show 0 < 4*p/3 by positivity) (length_pos hf)
    (spread_nonneg f w b p) (offset_tangent hf hw hp hpq hl hb)

end LowerPrice

end PeriodicFronts
