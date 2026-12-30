module
public import Solutions.ForwardLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite residence on the two legs of a section return
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C r a τ : ℝ} {P : ℝ → D d}

def launchTime (d C r : ℝ) := 200 / launchGap d C r

theorem Launch.duration_pos (h : Launch ε η d C r) : 0 < launchTime d C r :=
  div_pos (by norm_num) h.gap_pos

theorem Launch.duration_rate (h : Launch ε η d C r) (a : ℝ) :
    launchGap d C r / 10 * (a + launchTime d C r - a) = 20 := by
  have hp := h.gap_pos
  rw [add_sub_cancel_left,launchTime]
  field_simp
  ring

namespace Outgoing

theorem leg_left (h : Outgoing ε η C r P) (hτ : 0 < τ) :
    LegLaws ε η τ R (field ∘ P) (observe ∘ P) := by
  have hε := h.visc
  refine ⟨hε,h.relax,fun _ ht => h.field_deriv (hτ.trans_le ht),h.sensor_cont.continuousOn,
    fun _ _ ha hab => h.modulus (hτ.le.trans ha) hab,?_⟩
  intro a b ha hab k hk hf
  have hh := h.compress (hτ.le.trans ha) hab (show 0 < 7*k/ε by positivity) (le_refl 0)
    (fun t ht => by
      rw [F,mul_div_cancel₀ _ hε.ne']
      have he : field (P t) ≤ -k := hf t ht
      linarith)
  refine hh.trans ?_
  rw [zero_mul,add_zero,div_div_eq_mul_div]
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem leg_right (h : Outgoing ε η C r P) (hτ : 0 < τ) :
    LegLaws ε η τ reverseR (-(field ∘ P)) (-(observe ∘ P)) := by
  refine ⟨h.visc,h.relax,fun t ht => (h.field_deriv (hτ.trans_le ht)).neg.congr_deriv ?_,
    h.sensor_cont.neg.continuousOn,?_,?_⟩
  · simp only [reverseR,Pi.neg_apply,neg_neg,Function.comp_apply]
    ring
  · intro a b ha hab
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact h.modulus (hτ.le.trans ha) hab
  intro a b ha hab k hk hf
  refine le_trans (b := 0) ?_ (div_pos h.visc hk).le
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,sub_nonpos]
  rcases hab.eq_or_lt with rfl|hab
  · exact le_rfl
  have hl : 0*(b-a) ≤ (observe ∘ P) b - (observe ∘ P) a := by
    refine rate_lower hab h.sensor_cont.continuousOn fun t ht => ?_
    have he : 0 ≤ field (P t) := hk.le.trans (neg_le_neg_iff.mp (hf _ (Ioo_subset_Icc_self ht)))
    obtain ⟨b,v,hb,hv,hd⟩ := h.sensor_rate ((hτ.trans_le ha).trans ht.1)
    exact ⟨_,hd,add_nonneg (mul_nonneg hb.1.le (mul_nonneg (by norm_num) he)) hv.le⟩
  linarith

theorem far_sep (h : Outgoing ε η C r P) (ht : 0 ≤ t) :
    launchGap d C r ≤ B (frontLevel (P t) (|d|+r)) := by
  have hr := h.parameters.size.pos
  apply h.parameters.level_gap (h.front t) (h.wall ht) (h.sensor_upper ht).le (by positivity)
  have he := ((h.front t).far_gap hr.le).1
  unfold farSensor at he
  linarith only [he,h.buffer ht,hr]

theorem sensor_sep (h : Outgoing ε η C r P) (ht : 0 ≤ t) :
    launchGap d C r ≤ B (frontLevel (P t) |d|) := by
  apply h.parameters.level_gap (h.front t) (h.wall ht) (h.sensor_upper ht).le (abs_nonneg _)
  rw [(h.front t).tail_observe]
  linarith only [h.buffer ht,h.parameters.size.pos]

theorem left_time (h : Outgoing ε η C r P) (ha : 0 ≤ a) :
    ∃ t ∈ Icc a (a+launchTime d C r), -(1/10) < field (P t) := by
  by_contra! he
  have hl := h.parameters
  have hr := hl.size.pos
  have hu := lt_add_of_pos_right a hl.duration_pos
  have hi := rate_upper hu (h.far_cont r).continuousOn (H := -(launchGap d C r/10)) (by
    intro t ht
    have hn := ha.trans ht.1.le
    refine ⟨_,h.far_time (ha.trans_lt ht.1) r,?_⟩
    have hb := h.far_sep hn
    have hp := hl.far_correction h.visc (h.front t)
    unfold cutFlux F
    linarith only [hp,hb,hl.gap_pos,mul_le_mul_of_nonneg_left (he _ (Ioo_subset_Icc_self ht))
      (hl.gap_pos.le.trans hb)])
  simp only [Function.comp_apply,neg_mul,hl.duration_rate] at hi
  have hb := h.buffer (ha.trans hu.le)
  linarith only [hi,hb,h.sensor_upper ha,((h.front a).far_gap hr.le).2,hl.size.small,
    ((h.front (a+launchTime d C r)).far_gap hr.le).1,hr,high_bound,floor_nn d]

theorem right_time (h : Outgoing ε η C r P) (ha : 0 ≤ a) :
    ∃ t ∈ Icc a (a+launchTime d C r), field (P t) < 1/10 := by
  by_contra! he
  have hl := h.parameters
  have hu := lt_add_of_pos_right a hl.duration_pos
  have hi := rate_lower hu h.sensor_cont.continuousOn (H := launchGap d C r/10) (by
    intro t ht
    refine ⟨_,h.sensor_time (ha.trans_lt ht.1),?_⟩
    have hb := h.sensor_sep (ha.trans ht.1.le)
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) h.visc) ((h.front t).pos (d+|d|))
    unfold cutFlux F
    linarith only [hp,hb,hl.gap_pos,mul_le_mul_of_nonneg_left (he _ (Ioo_subset_Icc_self ht))
      (hl.gap_pos.le.trans hb)])
  rw [hl.duration_rate] at hi
  simp only [Function.comp_apply] at hi
  linarith only [hi,h.sensor_upper (ha.trans hu.le),observe_nonneg (P a),high_bound,hl.size.small]

end Outgoing
end PeriodicFronts

