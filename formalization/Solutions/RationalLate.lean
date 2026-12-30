module
public import Solutions.RationalMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Decay on the increasing part of the observation density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Cubic

theorem late_compare (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (hx : 0 ≤ x)
    (hs : x*poly x^2 ≤ Sweep.reach f/v) :
    late w (Sweep.profile f v) ≤ 1/high x * (23/1000) := by
  obtain ⟨c,hc⟩ := exists_cut hw
  have hu := high_pos hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.moment_plus (one_div_pos.mpr hu).le)
  rw [← intervalIntegral.integral_const_mul]
  have hi := on_segment ((plus_int hw).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1) from
      continuousOn_const.sub (continuousOn_id' _)) isCompact_Icc)
    le_rfl le_rfl zero_le_one
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (late_int hw (Sweep.profile_cont hf hv)) (hi.const_mul _) (fun t ht => ?_)
  rcases lt_or_ge t (387/1000) with h|h
  · simp only [plus_zero hw ⟨ht.1,h⟩,mul_zero,le_refl]
  have he : high x*v ≤ v+t*Sweep.reach f := by
    rw [le_div_iff₀ hv] at hs
    unfold high
    linarith only [hs,mul_le_mul_of_nonneg_right h (reach_pos hf).le]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nPlus_nonneg w t)
  refine (profile_growth hf hv (Ioo_subset_Icc_self ht)).trans ?_
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀
    (add_pos hv (mul_pos ht.1 (reach_pos hf))) hu]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht.2.le)]

theorem late_weight (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (hx : 0 ≤ x)
    (hs : x*poly x^2 ≤ Sweep.reach f/v) :
    late w (Sweep.profile f v) ≤ lateBound x * weight f w v := by
  apply le_trans (late_compare hf hw hv hx hs)
  have ht := high_pos hx
  unfold lateBound
  field_simp
  linarith only [weight_lower hf hw hv]

theorem front_bound (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c) (hx : 0 ≤ x)
    (hs : x*poly x^2 ≤ Sweep.reach f/v) :
    front f w v c (fun _ => 1) ≤
      (share f w v + (1-share f w v)*lateBound x) * weight f w v := by
  have hw := hc.speed
  have hb : 0 ≤ 1-share f w v := by linarith only [(share_bounds hf hw hv).2]
  simp only [front,mul_one]
  linarith only [early_good hf hw hv,
    mul_le_mul_of_nonneg_left (late_weight hf hw hv hx hs) hb,
    congrArg (share f w v * ·) (weight_parts hf hv hc)]

end RationalResponse

end PeriodicFronts
