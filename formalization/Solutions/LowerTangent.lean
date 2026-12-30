module
public import Solutions.LowerReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pressure tangent bound for the scaled deficit with two reference pressures
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def deficit (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q : ℝ) :=
  q * mass f w q (1-f.z sLow) - p * gap d

def length (f : Shape) := 1-f.z sLow

def variation (f : Shape) (w : ℝ → ℝ) :=
  ∫ x in Ico (f.z sLow) 1, CutCost.pressDist f w x

theorem variation_nonneg (f : Shape) (w : ℝ → ℝ) : 0 ≤ variation f w :=
  integral_nonneg (fun _ => abs_nonneg _)

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem length_pos : 0 < length f := sub_pos.mpr (hf.level low_band).2

include hw

theorem tangent (hp : 0 < p) (hpq : p ≤ q) (hl : press f w (f.z sLow) ≤ p) (a : ℝ) :
    (p+a)^2 * ((1+f.z sLow) * deficit d f w p q) ≤
      2 * (length f * a^2 + p * variation f w) := by
  have hz := hf.level low_band
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hv := ((weight_int hf hw (hp.trans_le hpq)).mono_set hi).const_mul q
  have hu := ((low_int hf).mono_set hi).const_mul p
  have ha := integrableOn_const (μ := volume) (s := Ico (f.z sLow) 1)
    (C := a^2) measure_Ico_lt_top.ne
  have hb := (CutCost.dist_int hf hw).const_mul p
  have he := setIntegral_mono_on (((hv.sub hu).const_mul (1+f.z sLow)).const_mul ((p+a)^2))
    (ha.add hb) measurableSet_Ico (fun x hx =>
      (mul_le_mul_of_nonneg_left (point hf hw hx hp hpq hl)
        (sq_nonneg (p+a))).trans (fraction_tangent hp (abs_nonneg _)))
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_sub hv hu,integral_const_mul,
    integral_const_mul,integral_add ha hb,setIntegral_const,integral_const_mul,volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hz.2.le),smul_eq_mul] at he
  rw [deficit,length,variation,← actual_outside hf,actual_level f hz,
    mass_level _ _ _ (levels_open hz)]
  linarith only [he]

omit hf hw in
theorem optimize (hp : 0 < p) (hr : 0 < r) (hu : 0 ≤ u)
    (h : ∀ a : ℝ, (p+a)^2 * x ≤ 2 * (r * a^2 + p*u)) :
    (p*r+u)*x ≤ 2*r*u := by
  have hi := h (u/r)
  field_simp at hi
  apply le_of_mul_le_mul_left _ (show 0 < p*r+u from by positivity)
  linarith only [hi]

theorem saturated (hp : 0 < p) (hpq : p ≤ q) (hl : press f w (f.z sLow) ≤ p) :
    (p*length f + variation f w) * ((1+f.z sLow)*deficit d f w p q) ≤
      2*length f*variation f w :=
  optimize hp (length_pos hf) (variation_nonneg _ _) (tangent hf hw hp hpq hl)

end LowerPrice

end PeriodicFronts
