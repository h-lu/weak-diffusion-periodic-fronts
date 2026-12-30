module
public import Solutions.WellPosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-time persistence of a negative initial feedback

The integrated whole-line equation controls the observation by a
square-root time modulus independent of the distribution of the tails.
The field itself has a linear modulus on bounded physical sets.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t M K c : ℝ}

theorem feedback_bound {q : D d} (hm : ‖q.val‖ ≤ M) :
    |feedback q| ≤ (7 + 30*(M+1)^2) * M + |drive 0| := by
  have hM := (norm_nonneg _).trans hm
  have he := drive_lip hm (show ‖(0 : Ambient)‖ ≤ M by simpa using hM)
  rw [dist_zero_right,drive_physical] at he
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub (feedback q) (drive 0)).trans
    (he.trans (mul_le_mul_of_nonneg_left hm (by positivity))))

theorem FlowBound.field_change {hε : 0 < ε} {hη : 0 < η} {q : D d}
    (hq : FlowBound hε hη q 1 M) (ht : t ∈ Icc (0 : ℝ) 1) :
    |field (evolveD hε hη q t) - field q| ≤
      ((7 + 30*(M+1)^2)*M + |drive 0|)/η * t := by
  let D := (7 + 30*(M+1)^2)*M + |drive 0|
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨hi,he,_⟩ := (evolveD_mild hε hη q).2.2 t h
  have he' := congrArg abs he
  rw [abs_mul, abs_of_pos hη] at he'
  rw [div_mul_eq_mul_div,le_div_iff₀' hη,he']
  refine abs_integral_le_integral_abs.trans ?_
  have h₀ : (∫ _ : ℝ in Ioo 0 t, D) = D*t := by
    rw [setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left h.le,smul_eq_mul,mul_comm]
  refine (integral_mono_ae hi.abs (integrableOn_const (C := D) measure_Ioo_lt_top.ne) ?_).trans h₀.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact feedback_bound (hq _ ⟨hs.1.le,hs.2.le.trans ht.2⟩)

theorem FlowBound.observe_change {hε : 0 < ε} {hη : 0 < η} {q : D d}
    (hq : FlowBound hε hη q 1 M) (ht : t ∈ Icc (0 : ℝ) 1) :
    |observe (evolveD hε hη q t) - observe q| ≤
      4*(2*ε*heatCost ε*√t + t*(7*M/4 + ‖refSource ε‖)) := by
  rw [observe_partialMass,observe_partialMass,← mul_sub,abs_mul,
    abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  exact mul_le_mul_of_nonneg_left
    ((ambientFlow_segment hε hη q.val zero_le_one).half_change (q := q) hε ht
      (fun s hs => (ambient_snd_le _).trans (hq _ hs)) 0) (by norm_num)

def feedbackModulus (ε η M t : ℝ) :=
  beta * ((3+30*(M+1)^2) * (((7+30*(M+1)^2)*M+|drive 0|)/η * t)
    + 4*(2*ε*heatCost ε*√t + t*(7*M/4+‖refSource ε‖)))

theorem FlowBound.feedback_change {hε : 0 < ε} {hη : 0 < η} {q : D d}
    (hq : FlowBound hε hη q 1 M) (ht : t ∈ Icc (0 : ℝ) 1) :
    |feedback (evolveD hε hη q t) - feedback q| ≤ feedbackModulus ε η M t := by
  have hm : ‖q.val‖ ≤ M := by simpa using hq 0 (left_mem_Icc.mpr zero_le_one)
  have hr := R_lip ((ambient_snd_le _).trans (hq t ht)) ((ambient_snd_le _).trans hm)
  rw [feedback,feedback,← mul_sub,abs_mul,abs_of_pos (show 0 < beta by norm_num [beta]),
    sub_sub_sub_comm, feedbackModulus]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (hr.trans (mul_le_mul_of_nonneg_left (hq.field_change ht) (by positivity)))
      (hq.observe_change ht))) (by norm_num [beta])

theorem uniform_field_drop (hε : 0 < ε) (hη : 0 < η) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ t b : ℝ, 0 < t ∧ 0 < b ∧ ∀ q : D d, ‖q.val‖ ≤ K → feedback q ≤ -c →
      field (evolveD hε hη q t) ≤ field q - b := by
  obtain ⟨M,_,hm⟩ := flowBound_ball (d := d) hε hη zero_le_one hK
  have h : Continuous (feedbackModulus ε η M) := by unfold feedbackModulus; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp ((h.tendsto 0).eventually_lt_const
    (show feedbackModulus ε η M 0 < c/2 by simpa [feedbackModulus] using half_pos hc))
  let t := min 1 δ
  have ht : 0 < t := lt_min one_pos hδ
  refine ⟨t,(c/2*t)/η,ht,by positivity,fun q hq hf => ?_⟩
  obtain ⟨hi,he,_⟩ := (evolveD_mild hε hη q).2.2 t ht
  have h₁ : ∀ s ∈ Ioo 0 t, feedback (evolveD hε hη q s) ≤ -(c/2) := by
    intro s hs
    have hs' : dist s 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]
      exact hs.2.trans_le (min_le_right _ _)
    have h₂ := (hm q hq).feedback_change ⟨hs.1.le,hs.2.le.trans (min_le_left _ _)⟩
    linarith only [hf,(abs_le.mp h₂).2,hd hs']
  have h₂ := integral_mono_ae hi (integrableOn_const (C := -(c/2)) measure_Ioo_lt_top.ne)
    ((ae_restrict_mem measurableSet_Ioo).mono h₁)
  rw [setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left ht.le,smul_eq_mul,← he] at h₂
  rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hη]
  linarith

end PeriodicFronts
