module
public import Solutions.TrialMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The lower logarithmic bound gives an inverse at every positive pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem log_identity (hv : 0 < v) :
    (∫ s in band, f.j s * recip f 1 v s) =
      width * (log (v + disp f sHigh) - log v) := by
  have hc : ContinuousOn (fun s => v + disp f s) band :=
    continuousOn_const.add (disp_cont hf)
  have hp (s : ℝ) (hs : s ∈ band) := add_pos_of_pos_of_nonneg hv (disp_nonneg hf hs)
  have hi := Radial.band_primitive (F := fun s => width * log (v + disp f s))
    (G := fun s => f.j s * recip f 1 v s)
    (continuousOn_const.mul (hc.log fun _ hs => (hp _ hs).ne'))
    (hf.j_cont.mul (recip_cont hf zero_le_one hv)) (by
      intro s hs
      refine ((((disp_deriv hf hs).const_add v).log (hp _ (Ioo_subset_Icc_self hs)).ne').const_mul
        width).congr_deriv ?_
      have ha := width_pos
      unfold recip
      rw [one_mul]
      field_simp
      <;> ring)
  rw [disp_low,add_zero,← mul_sub] at hi
  exact hi

include hw

theorem log_bound (hb : b ∈ Icc (0:ℝ) 1) (hv : 0 < v)
    (hc : Cubic.Cut w c) :
    Cubic.W w c * width * (log (disp f sHigh) - log v) ≤ mean f w b v * f.travel w := by
  have hi := total_floor hf hc (recip_cont hf zero_le_one hv)
    (fun _ hs => (recip_pos hf zero_le_one hv hs).le)
  rw [log_identity hf hv,← mul_assoc] at hi
  have hh : total f w (recip f 1 v) ≤ total f w (recip f b v) := by
    refine total_le hf hw (recip_cont hf zero_le_one hv) (recip_cont hf hb.1 hv) fun s hs => ?_
    exact one_div_le_one_div_of_le (denom_pos hf hb.1 hv hs)
      (add_le_add_right (mul_le_mul_of_nonneg_right hb.2 (disp_nonneg hf hs)) _)
  have hp : 0 < Cubic.W w c := lt_trans (by norm_num) hc.positive
  rw [mean,avg,div_mul_cancel₀ _ (hf.travel_pos hw).ne']
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (Real.log_le_log (disp_pos hf) (le_add_of_nonneg_left hv.le)) _)
    (mul_pos hp width_pos).le) (hi.trans hh)

theorem large_mean (hb : b ∈ Icc (0:ℝ) 1) (p : ℝ) :
    ∃ v : ℝ, 0 < v ∧ p ≤ mean f w b v := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hp : 0 < Cubic.W w c := lt_trans (by norm_num) hc.positive
  have ha := mul_pos hp width_pos
  let v := exp (log (disp f sHigh) - p * f.travel w / (Cubic.W w c * width))
  have hv : 0 < v := exp_pos _
  refine ⟨v,hv,le_of_mul_le_mul_right ?_ (hf.travel_pos hw)⟩
  have hi := log_bound hf hw hb hv hc
  unfold v at hi
  rw [log_exp,sub_sub_cancel,mul_div_cancel₀ _ ha.ne'] at hi
  exact hi

theorem mean_cont (hb : 0 ≤ b) : ContinuousOn (mean f w b) (Ioi (0:ℝ)) := by
  have ht : ContinuousOn (fun p : ℝ × ℝ => w p.2 * f.j p.2) (Ioi (0:ℝ) ×ˢ band) :=
    (hf.travel_cont hw).comp continuous_snd.continuousOn fun _ hp => hp.2
  have hd : ContinuousOn (fun p : ℝ × ℝ => disp f p.2) (Ioi (0:ℝ) ×ˢ band) :=
    (disp_cont hf).comp continuous_snd.continuousOn fun _ hp => hp.2
  exact (average_cont (F := fun v s => w s * f.j s * recip f b v s)
    isOpen_Ioi isCompact_Icc (ht.mul (continuousOn_const.div
      (continuous_fst.continuousOn.add (continuousOn_const.mul hd))
      fun _ hp => (denom_pos hf hb hp.1 hp.2).ne'))).div_const _

theorem root (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    ∃! v : ℝ, 0 < v ∧ mean f w b v = p := by
  obtain ⟨a,ha,he⟩ := large_mean hf hw hb p
  have hl : a ≤ 1/p := (le_div_iff₀ hp).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ ha).mp (he.trans (mean_bounds hf hw hb.1 ha).2))
  have hi : mean f w b (1/p) ≤ p := by
    simpa using (mean_bounds hf hw hb.1 (one_div_pos.mpr hp)).2
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc' hl
    ((mean_cont hf hw hb.1).mono (fun _ h => ha.trans_le h.1)) (show p ∈ Icc _ _ from ⟨hi,he⟩)
  have hc := ha.trans_le hv.1
  exact ⟨v,⟨hc,h⟩,fun u hu => (mean_anti hf hw hb.1).injOn hu.1 hc (hu.2.trans h.symm)⟩

end TrialFlow

end PeriodicFronts
