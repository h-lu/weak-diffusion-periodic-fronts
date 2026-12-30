module
public import Solutions.MovingCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!
# Integration against the signed speed variation including both endpoints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {F H V : ℝ → ℝ}

def form (w F : ℝ → ℝ) :=
  w sLow * F sLow - w sHigh * F sHigh + ∫ s in band, deriv w s * F s

theorem form_congr (w : ℝ → ℝ) (h : EqOn F H band) : form w F = form w H := by
  rw [form,form,h low_band,h high_band]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [h hs]

theorem form_scale (w F : ℝ → ℝ) (a : ℝ) :
    form w (fun s => a*F s) = a * form w F := by
  unfold form
  simp only [mul_left_comm _ a,integral_const_mul]
  ring

variable (hw : Speed w)
include hw

theorem form_sub (hf : ContinuousOn F band) (hh : ContinuousOn H band) :
    form w (fun s => F s - H s) = form w F - form w H := by
  unfold form
  simp only [mul_sub]
  rw [integral_sub (hw.2.2.2.mul_continuousOn hf isCompact_Icc)
    (hw.2.2.2.mul_continuousOn hh isCompact_Icc)]
  ring

theorem by_parts (hc : ContinuousOn H band) (hv : ContinuousOn V band)
    (hd : ∀ s ∈ Ioo sLow sHigh, HasDerivAt H (V s) s) :
    (∫ s in band, w s * V s) = -form w H := by
  have ho := band_order.le
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := w) (u' := deriv w) (v := H) (v' := V) (a := sLow) (b := sHigh)
    (by rw [uIcc_of_le ho]; exact hw.2.1)
    (by rw [uIcc_of_le ho]; exact hc)
    (by rw [min_eq_left ho,max_eq_right ho]; exact fun _ hx => Stationary.speed_interior hw hx)
    (by rw [min_eq_left ho,max_eq_right ho]; exact hd)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ho).mpr hw.2.2.2)
    (hv.intervalIntegrable_of_Icc ho)
  unfold form band
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ho]
  rw [he]
  ring

theorem form_const (a : ℝ) : form w (fun _ => a) = 0 := by
  have h := by_parts hw (H := fun _ => a) (V := fun _ => 0) continuousOn_const
    continuousOn_const (fun s _ => hasDerivAt_const s a)
  simpa using h.symm

theorem travel_form (hf : f.Valid d) : f.travel w = -form w f.r :=
  by_parts hw hf.r_cont hf.j_cont (fun _ => hf.shift_rate)

theorem log_form (hf : f.Valid d) (hx : x ∈ levels) :
    moment 1 f w x * f.travel w = -form w (fun s => log (f.vel s x)) := by
  rw [moment,div_mul_cancel₀ _ (hf.travel_pos hw).ne']
  have hp : ∀ s ∈ band, f.vel s x ≠ 0 := fun _ hs => (hf.vel_pos hs hx).ne'
  have he := by_parts hw ((vel_band hf x).log hp) (hf.j_cont.div (vel_band hf x) hp)
    (fun s hs => ((hf.shift_rate hs).const_add (f.u x)).log (hp s (Ioo_subset_Icc_self hs)))
  rw [← he]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp only [pow_one,Pi.div_apply]
  ring

end Moving

end PeriodicFronts
