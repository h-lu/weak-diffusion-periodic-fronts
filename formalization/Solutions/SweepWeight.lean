module
public import Solutions.SweepShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The positive denominator of the signed response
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
def tailPart (f : Shape) (v s : ℝ) := 1 - profile f v s

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hv

theorem tailPart_cont : ContinuousOn (tailPart f v) band :=
  continuousOn_const.sub (profile_cont hf hv)

theorem tailPart_pos (hs : s ∈ band) : 0 ≤ tailPart f v s :=
  sub_nonneg.mpr (profile_unit hf hv hs).2

include hw

theorem weight_eq :
    weight f w v = Cubic.W w 0 + late w (profile f v) - early w (profile f v) := by
  rw [weight,split hw (profile_cont hf hv),profile_low hf hv,profile_high]
  ring

omit hw in
theorem weight_parts (hc : Cubic.Cut w c) :
    weight f w v = Cubic.W w c + early w (tailPart f v) + late w (profile f v) := by
  have he : early w (tailPart f v) = Cubic.W w 0 - Cubic.W w c - early w (profile f v) := by
    rw [← hc.mass_minus,early,early,← intervalIntegral.integral_sub
      (Cubic.on_segment (Cubic.minus_int hc.speed) le_rfl le_rfl zero_le_one)
      (early_int hc.speed (profile_cont hf hv))]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [tailPart,sub_mul,one_mul]
  rw [he,weight_eq hf hc.speed hv]
  ring

theorem weight_lower : 525/1000 < weight f w v := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  rw [weight_parts hf hv hc]
  linarith only [hc.positive,early_pos (fun _ hs => tailPart_pos hf hv hs) w,
    late_pos (fun _ hs => (profile_unit hf hv hs).1) w]

theorem weight_upper : weight f w v ≤ 653/1000 := by
  have hl := late_upper (C := 1) hw (profile_cont hf hv) one_pos.le
    (fun _ ht => by rw [one_mul]; exact profile_tail hf hv ht)
  rw [weight_eq hf hw hv]
  linarith only [hl,(Cubic.W_ends hw).1.2,early_pos (fun _ hs => (profile_unit hf hv hs).1) w]

theorem weight_pos : 0 < weight f w v := lt_trans (by norm_num) (weight_lower hf hw hv)

theorem weight_drop :
    drop f v * weight f w v = sqMean f w 1 v * time f w := by
  have he := avg_form (F := recip f 1 v) (H := fun s => -1 * (recip f 1 v s)^2 + 0)
    hf hw (recip_cont hf zero_le_one hv) ((continuousOn_const.mul
      ((recip_cont hf zero_le_one hv).pow 2)).add continuousOn_const) (fun s hs => ?_)
  · rw [avg_affine (F := fun s => recip f 1 v s ^ 2) hf hw ((recip_cont hf zero_le_one hv).pow _)] at he
    rw [weight,← form_scale]
    simp only [recover_profile hf hv]
    rw [form_sub hw (recip_cont hf zero_le_one hv) continuousOn_const,form_const hw,sqMean]
    linarith only [he]
  have hh := ((disp_deriv hf hs).const_add v).inv (trial_den hf hv (Ioo_subset_Icc_self hs)).ne'
  unfold recip
  simp only [one_mul,one_div]
  refine hh.congr_deriv ?_
  rw [inv_pow]
  ring

end Sweep

end PeriodicFronts
