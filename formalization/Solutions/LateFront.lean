module
public import Solutions.LateFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint and continuous positive charges with a common height
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}
variable {J : ℝ}

def augmented (f : Shape) (w : ℝ → ℝ) (v c : ℝ) (F : ℝ → ℝ) :=
  front f w v c F + share f w v * localGap w F

theorem augment_eq (hc : Cubic.Cut w c) (f : Shape) (v : ℝ) (F : ℝ → ℝ) :
    augmented f w v c F =
      Cubic.W w c * share f w v * supplement w F c +
      late w (fun s => Sweep.profile f v s * F s) + early w (fun s => good f w v s * F s) := by
  have hw : 0 < Cubic.W w c := by linarith only [hc.positive]
  unfold augmented front supplement
  field_simp
  ring

theorem neg_gap (w F : ℝ → ℝ) : localGap w (fun s => -F s) = -localGap w F := by
  unfold localGap late
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem neg_augment (f : Shape) (w F : ℝ → ℝ) (v c : ℝ) :
    augmented f w v c (fun s => -F s) = -augmented f w v c F := by
  rw [augmented,augmented,front_negative,neg_gap]
  ring

theorem neg_supplement (w F : ℝ → ℝ) (c : ℝ) :
    supplement w (fun s => -F s) c = -supplement w F c := by
  rw [supplement,supplement,neg_gap]
  ring

variable (hf : f.Valid d) (hv : 0 < v) (hc : Cut w c)
include hf hv hc

theorem augment_bound (h : Limits F a H 0) (ht : supplement w F c ≤ a*H) :
    augmented f w v c F ≤ a*H*front f w v c (fun _ => 1) := by
  have hw := hc.speed
  have hh := (share_bounds hf hw hv).1
  have h₁ := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (show 0 ≤ Cubic.W w c by linarith only [hc.positive]) hh)
  have h₂ := h.late_cost hw (Sweep.profile_cont hf hv) (fun _ hs => (profile_unit hf hv hs).1)
  have h₃ := h.early_cost hw le_rfl (good_cont hf hv w) (fun _ _ => le_max_right _ _)
    hh (fun _ hs => good_bound hf hw hv hs)
  rw [augment_eq hc]
  simp only [front,mul_one,mul_zero,zero_mul,add_zero] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

end LateTrace

end PeriodicFronts
