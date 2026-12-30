module
public import Solutions.LowerAmount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An affine minorant for the mass density and a boundary pressure floor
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

open JointMass
variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem shell_floor (hx : x ∈ levels) (hp : 0 < p) :
    1 + (1/2-2*p*tariff f)*(1-x) ≤ 2*p*((1-x)*velocity f w x p) := by
  have hu := Sweep.product_support hf hw (levels_open hx) hp
  rw [Green.B_split] at hu
  apply le_of_mul_le_mul_left _ (show 0 < 1+x from by linarith only [hx.1])
  unfold tariff
  linarith only [hu,sq_nonneg (1-x)]

theorem mass_floor (hz : z ∈ levels) (hp : 0 < p) :
    (1-z) + (1/4-p*tariff f)*(1-z)^2 ≤ p * mass f w p (1-z) := by
  have hi : Ico z 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have ha := integrableOn_const (μ := volume) (s := Ico z 1)
    (C := (1:ℝ)) measure_Ico_lt_top.ne
  have hb := (linear_int.mono_set hi).const_mul (1/2-2*p*tariff f)
  have he := setIntegral_mono_on (ha.add hb) (((weight_int hf hw hp).mono_set hi).const_mul
    (2*p)) measurableSet_Ico (fun _ hx => shell_floor hf hw (hi hx) hp)
  simp only [Pi.add_apply] at he
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,linear_integral hz,
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hz.2.le),smul_eq_mul] at he
  rw [mass_level f w p (levels_open hz)]
  linarith only [he]

theorem boundary_price :
    length f ≤ press f w (f.z sLow) * (1+f.z sLow) * JointMass.amount d f := by
  have hz := hf.level low_band
  have hp := press_pos hf hw hz
  have hb := Sweep.product_support hf hw (levels_open hz) hp
  rw [recover_low hf hw hz,Green.B_split] at hb
  have hh := mul_le_mul_of_nonneg_left (EndGap.edge_mass hf)
    (mul_nonneg hp.le (add_nonneg zero_le_one hz.1))
  rw [JointMass.amount,tariff,length]
  linarith only [hh,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz.2.le)]

theorem boundary_floor (hp : press f w (f.z sLow) ≤ p) :
    length f ≤ p * (1+f.z sLow) * JointMass.amount d f := by
  have hh := (hf.level low_band).1
  have ht := (press_pos hf hw (hf.level low_band))
  have hm := pos_of_mul_pos_right ((length_pos hf).trans_le (boundary_price hf hw))
    (mul_nonneg ht.le (add_nonneg zero_le_one hh))
  exact (boundary_price hf hw).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (add_nonneg zero_le_one hh)) hm.le)

end LowerPrice

end PeriodicFronts
