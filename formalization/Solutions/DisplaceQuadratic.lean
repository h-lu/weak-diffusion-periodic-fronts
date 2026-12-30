module
public import Solutions.DisplaceContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sharp quadratic displacement bounds and a uniform bound on the high displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Observation
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d)
include hn hf

theorem upper (ht : t ∈ Icc (0:ℝ) 1) (h : scaledMass d ≤ disp f (Cubic.level t)) :
    (disp f (Cubic.level t) - scaledMass d)^2 ≤ t * disp f (Cubic.level t) := by
  have hd := (scaled_pos hn).trans_le h
  have he := upper_test hf ht (show scaledMass d / disp f (Cubic.level t) ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg (scaled_pos hn).le hd.le,(div_le_one hd).mpr h⟩)
  field_simp at he
  linarith only [he]

theorem lower (ht : t ∈ Icc (0:ℝ) 1) :
    scaledMass d * disp f (Cubic.level t) * (f.z sLow)^2 ≤
      (disp f (Cubic.level t) - t) * (scaledMass d + f.z sLow * disp f (Cubic.level t)) := by
  have hz : 0 < f.z sLow := by
    refine (hf.level low_band).1.lt_of_ne ?_
    intro he
    have h := actual_inside hf
    rw [← he,Ico_self,setIntegral_empty] at h
    exact (scaled_pos hn).ne h
  have hp := add_pos_of_pos_of_nonneg (scaled_pos hn)
    (mul_nonneg hz.le (disp_nonneg hf (Cubic.level_mem ht)))
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_le_mul_of_nonneg_right (lower_contact hf ht) hp.le,
    sq_nonneg ((scaledMass d + f.z sLow * disp f (Cubic.level t)) * f.z (Cubic.level t) -
      scaledMass d * f.z sLow)]

theorem reach_bound : (Sweep.reach f - scaledMass d)^2 ≤ Sweep.reach f := by
  have h := upper hn hf (right_mem_Icc.mpr (zero_le_one' ℝ))
  rw [Cubic.level_one,one_mul] at h
  exact h ((EndGap.scaled_upper hn).trans ((show (45:ℝ)/100 ≤ 1 by norm_num).trans
    (Sweep.reach_ge hf)))

theorem reach_lt : Sweep.reach f < 179/100 := by
  have he := reach_bound hn hf
  have hb := EndGap.scaled_upper hn
  have hg := Sweep.reach_ge hf
  by_contra! hc
  have ha : 0 ≤ Sweep.reach f - 45/100 := by linarith only [hg]
  have ht := pow_le_pow_left₀ ha (sub_le_sub_left hb (Sweep.reach f)) 2
  linarith only [ht,he,mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ Sweep.reach f - 11/100 by linarith only [hg])]

theorem tariff_lt : JointMass.tariff f < 187/200 := by
  unfold JointMass.tariff
  linarith only [reach_lt hn hf]

end Observation

end PeriodicFronts
