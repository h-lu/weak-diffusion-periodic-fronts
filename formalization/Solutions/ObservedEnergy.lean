module
public import Solutions.ObservedActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint constraints on the high observation and the derivative cost
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open Stationary Green TrialFlow TraceCost AnchorError
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def total (f : Shape) (w : ℝ → ℝ) := ∫ x in Ico 0 (f.z sLow), dev f w x

theorem dev_cont (hr : Regular f w) : ContinuousOn (dev f w) levels :=
  (regularity hr).cont.congr fun _ hx => (field_eq _ _ hx).symm

theorem dev_int (hf : f.Valid d) (hr : Regular f w) :
    IntegrableOn (dev f w) (Ico 0 (f.z sLow)) :=
  (((dev_cont hr).mono (shorter (hf.level low_band))).integrableOn_compact
    isCompact_Icc).mono_set Ico_subset_Icc_self

theorem square_int (hf : f.Valid d) (hr : Regular f w) :
    IntegrableOn (fun x => dev f w x ^ 2) (Ico 0 (f.z sLow)) :=
  ((((dev_cont hr).pow 2).mono (shorter (hf.level low_band))).integrableOn_compact
    isCompact_Icc).mono_set Ico_subset_Icc_self

theorem energy_line (hf : f.Valid d) (hr : Regular f w) (a : ℝ) :
    gradSize f w ^ 2 + 2*a*total f w - f.z sLow*a^2 ≤ (TrialFlow.trial d f w).Ni^2 := by
  have hi := (dev_int hf hr).const_mul (2*a)
  have hj : IntegrableOn (fun _ => a^2) (Ico 0 (f.z sLow)) :=
    integrableOn_const measure_Ico_lt_top.ne
  have he := setIntegral_mono_on (hi.sub hj) (square_int hf hr) measurableSet_Ico
    (fun x _ => show 2*a*dev f w x-a^2 ≤ dev f w x^2 by linarith only [sq_nonneg (a-dev f w x)])
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi hj,integral_const_mul,setIntegral_const,
    Real.volume_real_Ico_of_le (hf.level low_band).1,sub_zero,smul_eq_mul] at he
  rw [split_energy hf hr,total,add_sub_assoc]
  exact add_le_add le_rfl he

theorem energy_mean (hf : f.Valid d) (hr : Regular f w) :
    total f w ^ 2 ≤ f.z sLow * ((TrialFlow.trial d f w).Ni^2 - gradSize f w ^ 2) := by
  rcases (hf.level low_band).1.eq_or_lt with hz|hz
  · simp only [total,← hz,Ico_self,setIntegral_empty,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_mul,le_refl]
  have he := energy_line hf hr (total f w / f.z sLow)
  field_simp at he
  linarith only [he]

theorem high_energy (hf : f.Valid d) (hr : Regular f w) :
    f.z sLow * ShiftMode.high f w ^ 2 + gradSize f w ^ 2 ≤
      (TrialFlow.trial d f w).Ni^2 + 2 * |ShiftMode.high f w| * radius f * gradSize f w := by
  have ha := (le_abs_self (ShiftMode.high f w *
    (f.z sLow * ShiftMode.high f w - total f w)))
  rw [abs_mul,abs_sub_comm] at ha
  have hb : |total f w - f.z sLow * ShiftMode.high f w| ≤ radius f * gradSize f w :=
    averaged hf hr
  linarith only [energy_line hf hr (ShiftMode.high f w),
    ha.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))]

end ObservedMean

end PeriodicFronts
