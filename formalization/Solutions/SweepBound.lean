module
public import Solutions.SweepAbsolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pointwise response bound with the high observation difference kept separate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {F : ℝ → ℝ}

theorem action_estimate (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
    (hF : ContinuousOn F band) (h₀ : F sLow = 0) (h : ∀ s ∈ band, |F s| ≤ C) :
    |action f w v F - share f w v * localGap w F| ≤
      64/100 * C * weight f w v := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hC := (abs_nonneg _).trans (h sLow low_band)
  rw [action_decompose hf hv hc hF,h₀,mul_zero,mul_zero,zero_add,add_sub_cancel_right]
  refine (abs_sub _ _).trans ?_
  linarith only [front_abs hf hv hc hF h,back_abs hf hv hw hF h,
    mul_le_mul_of_nonneg_left (variation hf hv hc) hC]

theorem action_bound (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
    (hF : ContinuousOn F band) (h₀ : F sLow = 0) (h : ∀ s ∈ band, |F s| ≤ C) :
    |action f w v F / weight f w v| ≤ 64/100*C + |localGap w F| := by
  rw [abs_div,abs_of_pos (weight_pos hf hw hv),div_le_iff₀ (weight_pos hf hw hv)]
  have he := abs_sub_abs_le_abs_sub (action f w v F) (share f w v * localGap w F)
  rw [abs_mul,abs_of_nonneg (share_bounds hf hw hv).1] at he
  linarith only [he,action_estimate hf hw hv hF h₀ h,
    mul_le_mul_of_nonneg_right ((share_bounds hf hw hv).2.trans
      (weight_lower hf hw hv).le) (abs_nonneg (localGap w F))]

theorem response_bound (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hy : y ∈ levels)
    (h : ∀ s ∈ band, |TrialFlow.signal f w s| ≤ C) :
    |(TrialFlow.trial d f w).response p y| ≤
      64/100*C + |localGap w (TrialFlow.signal f w)| := by
  rw [response_action hf hw hp hy]
  exact action_bound hf hw (velocity_pos hf hw (levels_open hy) hp) (signal_cont hf hw)
    (by simp [TrialFlow.signal]) h

theorem localGap_const (hw : Speed w) (hF : ContinuousOn F band)
    (h : ∀ s ∈ band, |F sHigh - F s| ≤ C) :
    |localGap w F| ≤ 239/1000*C := by
  have hC := (abs_nonneg _).trans (h sHigh high_band)
  have he := late_abs (F := fun s => F sHigh - F s) (H := fun _ => 1) hw
    (continuousOn_const.sub hF) continuousOn_const (fun _ _ => zero_le_one) h
  unfold localGap late
  simp only [late,one_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (Cubic.mass_bounds hw).2 hC).trans_eq (mul_comm _ _))

end Sweep

end PeriodicFronts
