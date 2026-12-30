module
public import Solutions.LaunchBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The upper excursion before first return with no compact invariant set
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C r a b A : ℝ} {P : ℝ → D d}

namespace Outgoing

theorem field_upper (h : Outgoing ε η C r P) (ht : 0 ≤ t) : field (P t) < 2 := by
  by_contra! h₁
  have hz : (field ∘ P) 0 < 2 := by
    rw [Function.comp_apply,h.electric]
    linarith only [field_numbers.2.1,el_bound.2]
  obtain ⟨s,hs,he,_,hd⟩ := first_up h.field_cont.continuousOn ht hz h₁
  have hm := hd _ (h.field_deriv hs.1)
  change field (P s) = 2 at he
  rw [he] at hm
  have hh : R 2 < observe (P s) := by
    linarith only [(cubic_outer le_rfl).1,observe_nonneg (P s)]
  exact hm.not_gt (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num [beta]) (sub_neg.mpr hh)) h.relax)

def upper (r : ℝ) (p : D d) := farSensor r p + r*(max (field p - eL) 0)^2

theorem upper_gap (h : Outgoing ε η C r P) (ht : 0 ≤ t) :
    observe (P t) - 4*r ≤ upper r (P t) ∧
    upper r (P t) ≤ farSensor r (P t)+9*r ∧ farSensor r (P t) ≤ observe (P t) := by
  have hr := h.parameters.size.pos.le
  have he : max (field (P t)-eL) 0 ≤ 3 :=
    max_le (by linarith [h.field_upper ht,el_bound.1]) (by norm_num)
  have hu := pow_le_pow_left₀ (le_max_right _ _) he 2
  have hv := (h.front t).far_gap hr
  refine ⟨hv.1.trans (le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _))),?_,hv.2⟩
  unfold upper
  linarith only [mul_le_mul_of_nonneg_left hu hr]

theorem wall_upto (h : Outgoing ε η C r P) (ht : 0 ≤ t)
    (hs : ∀ u ∈ Icc 0 t, observe (P u) ≤ sHigh+40*r) : CostWall (P t) C :=
  h.cost_wall h.initial ht fun s hs' => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (h.parameters.radius (h.front _) (hs s hs')) (by norm_num))
    h.parameters.wall

theorem upper_rate (h : Outgoing ε η C r P) (ht : 0 < t)
    (hs : ∀ u ∈ Icc 0 t, observe (P u) ≤ sHigh+40*r)
    (ha : sHigh+r ≤ farSensor r (P t)) :
    ∃ v, HasDerivAt (upper r ∘ P) v t ∧ v < 0 := by
  have hl := h.parameters
  have hr := hl.size.pos
  let x := |d|+r
  let z := frontLevel (P t) x
  have hx : 0 < x := add_pos_of_nonneg_of_pos (abs_nonneg _) hr
  have hb : B z ∈ Ioc (0:ℝ) 1 := ⟨B_pos ((h.front t).level_mem _),B_le_one _⟩
  have hh := h.wall_upto ht.le hs
  have h₁ : launchGap d C r ≤ B z := by
    apply hl.level_gap (h.front t) hh (hs _ (right_mem_Icc.mpr ht.le)) hx.le
    unfold farSensor at ha
    unfold x
    linarith only [ha,hl.margin,hr,band_width]
  have hp := (hl.far_correction h.visc (h.front t)).trans_le
    (div_le_div_of_nonneg_right h₁ (by norm_num))
  have hf := ((cut_square _).comp t ((h.field_deriv ht).sub_const eL)).const_mul r
  refine ⟨_,(h.far_time ht r).fun_add hf,?_⟩
  exact upper_tilt_negative hr h.relax (by linarith only [hl.box.relax,h.relax])
    (h.field_upper ht.le).le (ha.trans ((h.front t).far_gap hr.le).2) hb
    (by linarith only [hp,hb.2]) hp

theorem upper_excursion (h : Outgoing ε η C r P) (ha : 0 ≤ a) (ht : a ≤ t)
    (hs : ∀ u ∈ Icc 0 t, observe (P u) ≤ sHigh+40*r) (hA : sHigh ≤ A)
    (hi : observe (P a) ≤ A) : observe (P t) < A+20*r := by
  have hc : Continuous (upper r ∘ P) := (h.far_cont r).add
    (continuous_const.mul (((h.field_cont.sub continuous_const).max continuous_const).pow 2))
  obtain ⟨s,h₁,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc.continuousOn
  by_contra! hu
  have hr := h.parameters.size.pos
  have h₂ := (h.upper_gap (ha.trans ht)).1.trans
    (show upper r (P t) ≤ upper r (P s) from hm (right_mem_Icc.mpr ht))
  have h₃ := (h.upper_gap (ha.trans h₁.1)).2.1
  have hv : A+r ≤ farSensor r (P s) := by linarith only [hu,hr,h₂,h₃]
  have h₄ : a < s := by
    refine h₁.1.lt_of_ne ?_
    rintro rfl
    linarith only [hv,hr,hi,(h.upper_gap ha).2.2]
  obtain ⟨_,hd,hv'⟩ := h.upper_rate (ha.trans_lt h₄)
    (fun _ hx => hs _ (Icc_subset_Icc_right h₁.2 hx)) ((add_le_add_left hA _).trans hv)
  exact hv'.not_ge (deriv_left_sign h₄ hd.hasDerivWithinAt
    fun _ hx => hm (Icc_subset_Icc_right h₁.2 hx))

theorem sensor_upper (h : Outgoing ε η C r P) (ht : 0 ≤ t) :
    observe (P t) < sHigh+40*r := by
  by_contra! hu
  have hr := h.parameters.size.pos
  obtain ⟨s,hs,he,hb,_⟩ := first_up h.sensor_cont.continuousOn ht
    (show observe (P 0) < sHigh+40*r by linarith only [h.sensor.2,hr]) hu
  have hh : ∀ u ∈ Icc 0 s, observe (P u) ≤ sHigh+40*r := by
    intro u hu
    rcases hu.2.eq_or_lt with h₁|h₁
    · rw [h₁]; exact he.le
    exact (hb u ⟨hu.1,h₁⟩).le
  have hil := h.upper_excursion le_rfl hs.1.le hh
    (show sHigh ≤ sHigh+20*r by linarith only [hr]) h.sensor.2
  change observe (P s) = _ at he
  linarith only [hil,he]

theorem wall (h : Outgoing ε η C r P) (ht : 0 ≤ t) : CostWall (P t) C :=
  h.wall_upto ht fun _ hu => (h.sensor_upper hu.1).le

theorem upper_after (h : Outgoing ε η C r P) (ha : 0 ≤ a) (hi : observe (P a) ≤ sHigh)
    (ht : a ≤ t) : observe (P t) < sHigh+20*r :=
  h.upper_excursion ha ht (fun _ hu => (h.sensor_upper hu.1).le) le_rfl hi

end Outgoing
end PeriodicFronts

