module
public import Solutions.ForwardUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform lower barrier and continuity modulus on forward sections
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C r a b H k : ℝ} {P : ℝ → D d}

theorem Forward.sensor_rate (h : Forward ε η P) (ht : 0 < t) :
    ∃ b v : ℝ, b ∈ Ioc (0:ℝ) 1 ∧ 0 < v ∧
    HasDerivAt (observe ∘ P) (b*F (field (P t))+v) t :=
  ⟨_,_,⟨B_pos ((h.front t).level_mem _),B_le_one _⟩,
    mul_pos (mul_pos (by norm_num) h.visc) ((h.front t).pos _),h.sensor_time ht⟩

theorem Forward.compress (h : Forward ε η P) (ha : 0 ≤ a) (hab : a ≤ b)
    (hk : 0 < k) (hH : 0 ≤ H)
    (hf : ∀ t ∈ Icc a b, F (field (P t)) + ε*k ≤ 4*H) :
    observe (P b)-observe (P a) ≤ 4*(log 2/k+H*(b-a)) := by
  rcases hab.eq_or_lt with rfl|hab
  · have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    simp only [sub_self,mul_zero,add_zero]
    positivity
  have hp := h.mild.prescribed
  exact (hp.hasProfile h.visc).compress (hp.regular h.visc) h.visc ha hab hk hH hf

namespace Outgoing

theorem field_lower (h : Outgoing ε η C r P) (ht : 0 ≤ t) : -2 < field (P t) := by
  by_contra! h₁
  have hz : -2 < (field ∘ P) 0 := by
    rw [Function.comp_apply,h.electric]
    linarith only [field_numbers.1]
  obtain ⟨s,hs,he,_,hd⟩ := first_down h.field_cont.continuousOn ht hz h₁
  have hm := hd _ (h.field_deriv hs.1)
  change field (P s) = -2 at he
  rw [he] at hm
  have hh : observe (P s) < R (-2) := by
    linarith only [h.sensor_upper hs.1.le,high_bound,h.parameters.size.small,
      show (24:ℝ) < R (-2) by norm_num [R]]
  exact hm.not_gt (div_pos (mul_pos (by norm_num [beta]) (sub_pos.mpr hh)) h.relax)

def lower (r : ℝ) (p : D d) := observe p - r*(max (eR-field p) 0)^2

theorem lower_rate (h : Outgoing ε η C r P) (ht : 0 < t)
    (hs : observe (P t)+r ≤ sLow) :
    ∃ v, HasDerivAt (lower r ∘ P) v t ∧ 0 < v := by
  obtain ⟨b,v,hb,hv,hd⟩ := h.sensor_rate ht
  have hn := lower_tilt_positive h.parameters.size.pos h.relax
    (by linarith only [h.parameters.box.relax,h.relax]) (h.field_lower ht.le).le hs hb hv
  have hu := ((cut_square _).comp t ((h.field_deriv ht).const_sub eR)).const_mul r
  refine ⟨_,(hd.fun_sub hu).congr_deriv ?_,hn⟩
  simp only [Function.comp_apply]
  ring

theorem sensor_lower (h : Outgoing ε η C r P) (ht : 0 ≤ t) :
    sLow-20*r ≤ observe (P t) := by
  have hc : Continuous (lower r ∘ P) := h.sensor_cont.sub (continuous_const.mul
    (((continuous_const.sub h.field_cont).max continuous_const).pow 2))
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc.continuousOn
  have hr := h.parameters.size.pos
  have he : lower r (P s) ≤ observe (P t) :=
    (hm (right_mem_Icc.mpr ht)).trans (sub_le_self _ (mul_nonneg hr.le (sq_nonneg _)))
  have hh : max (eR-field (P s)) 0 ≤ 3 :=
    max_le (by linarith only [h.field_lower hs.1,er_bound.2]) (by norm_num)
  by_contra! hu
  have ha : observe (P s)+r ≤ sLow := by
    unfold lower at he
    linarith only [hu,hr,he,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) hh 2) hr.le]
  have hs' : 0 < s := by
    refine hs.1.lt_of_ne ?_
    rintro he
    rw [← he] at ha
    linarith only [ha,h.sensor.1,band_width,h.parameters.size.small]
  obtain ⟨v,hd,hv⟩ := h.lower_rate hs' ha
  exact (neg_neg_of_pos hv).not_ge (deriv_left_sign hs' hd.neg.hasDerivWithinAt
    fun _ hx => neg_le_neg (hm (Icc_subset_Icc_right hs.2 hx)))

theorem buffer (h : Outgoing ε η C r P) (ht : 0 ≤ t) : floorS d+8*r ≤ observe (P t) := by
  linarith only [h.sensor_lower ht,h.parameters.margin]

theorem modulus (h : Outgoing ε η C r P) (ha : 0 ≤ a) (hab : a ≤ b) :
    |observe (P b)-observe (P a)| ≤ 15*(b-a)+4*ε := by
  rw [abs_le]
  have hε := h.visc
  constructor
  · rcases hab.eq_or_lt with rfl|hab
    · linarith
    have hi : -14*(b-a) ≤ (observe ∘ P) b - (observe ∘ P) a := by
      refine rate_lower hab h.sensor_cont.continuousOn ?_
      intro t ht
      obtain ⟨u,v,hu,hv,hd⟩ := h.sensor_rate (ha.trans_lt ht.1)
      refine ⟨_,hd,?_⟩
      unfold F
      linarith only [hu.2,hv,mul_le_mul_of_nonneg_left
        (h.field_lower (ha.trans ht.1.le)).le hu.1.le]
    simp only [Function.comp_apply] at hi
    linarith
  have hh := h.compress ha hab (inv_pos.mpr hε)
    (show (0:ℝ) ≤ 15/4 by norm_num) (fun t ht => by
      rw [F,mul_inv_cancel₀ hε.ne']; linarith only [h.field_upper (ha.trans ht.1)])
  rw [div_inv_eq_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) hε.le]

end Outgoing
end PeriodicFronts

