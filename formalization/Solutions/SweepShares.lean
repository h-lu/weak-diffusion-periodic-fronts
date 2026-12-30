module
public import Solutions.SweepMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control of the positive and negative masses of the response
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

variable {F H : ℝ → ℝ}

theorem early_mono (hw : Speed w) (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (h : ∀ s ∈ band, F s ≤ C * H s) : early w F ≤ C * early w H := by
  rw [early,early,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (early_int hw hF)
    ((early_int hw hH).const_mul C) (fun t ht => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ (Cubic.level_mem ht)) (Cubic.nMinus_nonneg _ _)

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem good_le (hs : s ∈ band) :
    good f w v s ≤ share f w v * tailPart f v s := by
  obtain ⟨ha,hb⟩ := share_bounds hf hw hv
  have he := mul_nonneg (show 0 ≤ 1-share f w v by linarith only [hb])
    (profile_unit hf hv hs).1
  exact max_le (by unfold tailPart; linarith only [he])
    (mul_nonneg ha (tailPart_pos hf hv hs))

theorem bad_le (hs : s ∈ band) :
    bad f w v s ≤ (1-share f w v) * profile f v s := by
  obtain ⟨ha,hb⟩ := share_bounds hf hw hv
  have he := mul_nonneg ha (sub_nonneg.mpr (profile_unit hf hv hs).2)
  exact max_le (by linarith only [he]) (mul_nonneg
    (by linarith only [hb]) (profile_unit hf hv hs).1)

theorem early_good :
    early w (good f w v) ≤ share f w v * early w (tailPart f v) :=
  early_mono hw (good_cont hf hv w) (tailPart_cont hf hv) (fun _ hs => good_le hf hw hv hs)

theorem late_profile :
    late w (profile f v) ≤ 23/548 * weight f w v := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have he := late_upper (C := 1) hw (profile_cont hf hv) one_pos.le
    (fun _ ht => by rw [one_mul]; exact profile_tail hf hv ht)
  rw [weight_parts hf hv hc]
  linarith only [he,hc.positive,early_pos (fun _ hs => tailPart_pos hf hv hs) w]

theorem back_estimate :
    back f w v (fun _ => 1) ≤ (1-share f w v)/5 * weight f w v := by
  have ha := share_bounds hf hw hv
  have hb : 0 ≤ 1-share f w v := by linarith only [ha.2]
  have hh := early_mono hw (bad_cont hf hv w) (profile_cont hf hv)
    (fun _ hs => bad_le hf hw hv hs)
  have he := early_upper (C := 1) hw (profile_cont hf hv) one_pos.le
    (fun _ ht => (profile_unit hf hv (Cubic.level_mem ht)).2)
  simp only [back,mul_one]
  linarith only [hh,mul_le_mul_of_nonneg_left he hb,
    mul_le_mul_of_nonneg_left (weight_lower hf hw hv).le hb]

omit hw in
theorem front_estimate (hc : Cubic.Cut w c) :
    front f w v c (fun _ => 1) ≤
      (share f w v + (1-share f w v)*(23/548)) * weight f w v := by
  have hb : 0 ≤ 1-share f w v := by linarith only [(share_bounds hf hc.speed hv).2]
  simp only [front,mul_one]
  linarith only [early_good hf hc.speed hv,
    mul_le_mul_of_nonneg_left (late_profile hf hc.speed hv) hb,
    congrArg (share f w v * ·) (weight_parts hf hv hc)]

omit hw in
theorem front_uniform (hc : Cubic.Cut w c) :
    front f w v c (fun _ => 1) ≤ 545/1000 * weight f w v := by
  linarith only [front_estimate hf hv hc,
    mul_le_mul_of_nonneg_right (share_bounds hf hc.speed hv).2 (weight_pos hf hc.speed hv).le,
    weight_pos hf hc.speed hv]

end Sweep

end PeriodicFronts
