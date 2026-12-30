module
public import Solutions.AnchorObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed high-observation coefficient after extracting the constant signal
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace AnchorError
open Stationary Green TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def coefficient (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  1 - Cubic.W w 0 * (1-share f w v) / weight f w v

def remainder (f : Shape) (w U : ℝ → ℝ) (v s : ℝ) :=
  centeredProfile f w v s * gapSignal f U s

def fluctuation (f : Shape) (w U : ℝ → ℝ) (v : ℝ) :=
  (late w (remainder f w U v) - Sweep.early w (remainder f w U v)) / weight f w v

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem coefficient_bounds :
    coefficient f w v ∈ Icc (1 - 6/5*(1-share f w v)) (1 - 629/653*(1-share f w v)) := by
  have hl := (Cubic.W_ends hw).1
  have ht := weight_lower hf hw hv
  have hh := weight_upper hf hw hv
  have h₁ : Cubic.W w 0 / weight f w v ∈ Icc (629/653:ℝ) (6/5) := by
    rw [mem_Icc,le_div_iff₀ (weight_pos hf hw hv),div_le_iff₀ (weight_pos hf hw hv)]
    exact ⟨by linarith only [hl.1,hh],by linarith only [hl.2,ht]⟩
  have h₂ : 0 ≤ 1 - share f w v := by linarith only [(share_bounds hf hw hv).2]
  rw [coefficient,← div_mul_eq_mul_div]
  exact ⟨sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h₁.2 h₂),
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h₁.1 h₂)⟩

theorem coefficient_range : coefficient f w v ∈ Icc (-(1/5:ℝ)) (543/1000) := by
  have hc := coefficient_bounds hf hw hv
  have ha := share_bounds hf hw hv
  exact ⟨by linarith only [ha.1,hc.1],by linarith only [ha.2,hc.2]⟩

omit hw in
theorem remainder_cont (hu : Smooth U) (w : ℝ → ℝ) :
    ContinuousOn (remainder f w U v) band :=
  (cent_cont hf hv w).mul (gap_cont hf hu)

theorem response_split (hu : Smooth U) (he : U (f.z sLow) = 0) :
    TraceCost.response f w v U =
      coefficient f w v * U (f.z sHigh) + fluctuation f w U v := by
  have hc : ContinuousOn (obs f U) band :=
    at_crossings hf (hu.cont.mono (shorter (hf.level low_band)))
  have ha : action f w v (gapSignal f U) =
      action f w v (obs f U) - U (f.z sHigh) * weight f w v := by
    rw [show gapSignal f U = (fun s => obs f U s - U (f.z sHigh)) from rfl,
      action_sub (H := fun _ => U (f.z sHigh)) hf hw hv hc
      continuousOn_const,action_const hf hw hv]
  have hl : gapSignal f U sLow = -U (f.z sHigh) := by rw [gapSignal,obs,obs,he,zero_sub]
  rw [action_split hf hw hv (gap_cont hf hu),gap_high,hl,mul_zero,mul_zero,add_zero] at ha
  rw [TraceCost.response,coefficient,fluctuation]
  have hm := weight_pos hf hw hv
  unfold remainder
  field_simp
  linarith only [ha]

end AnchorError

end PeriodicFronts
