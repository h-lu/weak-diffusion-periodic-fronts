module
public import Solutions.UpperExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A global affine bound on the clipped width at the actual pressure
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

def reserve (d : ℝ) (f : Shape) :=
  gap d + JointMass.tariff f * capLength d ^ 2

def shift (d : ℝ) (f : Shape) :=
  (1-f.z sLow)/(2*reserve d f)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf

theorem reserve_pos : 0 < reserve d f :=
  add_pos_of_pos_of_nonneg hn.1 (mul_nonneg (JointMass.tariff_pos hf).le (sq_nonneg _))

theorem shift_pos : 0 < shift d f :=
  div_pos (sub_pos.mpr (hf.level low_band).2) (mul_pos two_pos (reserve_pos hn hf))

theorem reserve_shift : reserve d f * shift d f = (1-f.z sLow)/2 := by
  have hh := reserve_pos hn hf
  rw [shift]
  field_simp

include hw

theorem outer_price (hy : y ∈ Ico (f.z sLow) 1) :
    let p := press f w y
    p * mass f w p (CutCost.outerWidth d f w y) ≤ p*gap d + (1-y)/2 := by
  have hx := outer_mem hf hy
  have hp := press_pos hf hw hx
  dsimp only
  rw [CutCost.outerWidth,EndGap.priced hn hf hw hp (Ico_subset_Icc_self hy)]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans ?_
  linarith only [actual_excess hf hw hx]

theorem mass_width_floor (hp : 0 < p) (hu : u ∈ Ioc 0 (capLength d)) :
    u + (1/4-p*JointMass.tariff f)*u^2 ≤ p * mass f w p u := by
  have hz : 1-u ∈ levels := ⟨sub_nonneg.mpr (hu.2.trans (cap_spec hn).1.2.le),
    sub_lt_self _ hu.1⟩
  simpa only [sub_sub_cancel] using LowerPrice.mass_floor hf hw hz hp

theorem outer_quadratic (hy : y ∈ Ico (f.z sLow) 1) :
    let p := press f w y
    let u := CutCost.outerWidth d f w y
    u + (1/4-p*JointMass.tariff f)*u^2 ≤ p*gap d + (1-y)/2 := by
  have he := CutCost.width_mem hn hf hw hy
  exact (mass_width_floor hn hf hw (press_pos hf hw (outer_mem hf hy)) ⟨he.1,he.2.2⟩).trans
    (outer_price hn hf hw hy)

theorem outer_affine (hy : y ∈ Ico (f.z sLow) 1) :
    CutCost.outerWidth d f w y + CutCost.outerWidth d f w y ^ 2/4 ≤
      (1-y)/2 + reserve d f * press f w y := by
  have he := CutCost.width_mem hn hf hw hy
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1.le he.2.2 2)
    (mul_pos (press_pos hf hw (outer_mem hf hy)) (JointMass.tariff_pos hf)).le
  rw [reserve]
  linarith only [outer_quadratic hn hf hw hy,hh]

theorem shifted_width (hy : y ∈ Ico (f.z sLow) 1) :
    CutCost.outerWidth d f w y ≤ reserve d f * (shift d f + press f w y) := by
  rw [mul_add,reserve_shift hn hf]
  linarith only [outer_affine hn hf hw hy,hy.1,sq_nonneg (CutCost.outerWidth d f w y)]

end UpperPrice

end PeriodicFronts
