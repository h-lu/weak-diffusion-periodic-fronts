module
public import Solutions.SectionFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Whole-line mass as a supporting-line formula for the section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

def frontTail (p : D d) (x : ℝ) :=
  observe p + 4 * anchored (frontN p) (d-x)

def frontR (p : D d) := frontTail p 0

def frontCost (p : D d) (y : ℝ) :=
  frontTail p (frontQ p y) + 2*(1-y)*frontQ p y

namespace Front

theorem anchor (h : Front p) (x : ℝ) :
    anchored (frontN p) (d+x) - anchored (frontN p) (d-x) = x := by
  let G (z : ℝ) := anchored (frontN p) (d+z) - anchored (frontN p) (d-z) - z
  have ha := anchored_deriv h.diff.continuous
  have hg (z : ℝ) : HasDerivAt G 0 z := by
    refine ((((ha _).comp_const_add d z).fun_sub ((ha _).comp_const_sub d z)).fun_sub
      (hasDerivAt_id' z)).congr_deriv ?_
    rw [h.reflect]
    ring
  have he := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
    (fun z => (hg z).deriv) x 0
  simpa only [G,add_zero,sub_zero,sub_self,sub_eq_zero] using he

theorem tail_observe (h : Front p) : frontTail p |d| = observe p - floorS d := by
  have hz : anchored (frontN p) 0 = 0 := intervalIntegral.integral_same
  rw [frontTail,floorS]
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd,sub_self,hz,max_eq_right (neg_nonpos.mpr hd)]
    ring
  have he := h.anchor (-d)
  rw [add_neg_cancel,hz] at he
  rw [abs_of_nonpos hd,max_eq_left (neg_nonneg.mpr hd)]
  linarith only [he]

theorem tail_deriv (h : Front p) (x : ℝ) :
    HasDerivAt (frontTail p) (-4*frontN p (d-x)) x := by
  refine ((((anchored_deriv h.diff.continuous _).comp_const_sub d x).const_mul 4).const_add
    (observe p)).congr_deriv ?_
  ring

theorem tail_limit (h : Front p) : Tendsto (frontTail p) atTop (𝓝 0) := by
  have hi := (observe_integrable p).congr (ae_restrict_of_ae h.version.symm)
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at hi
  have hl : Tendsto (fun x : ℝ => d-x) atTop atBot := tendsto_atBot.mpr
    fun a => (eventually_ge_atTop (d-a)).mono fun x hx => sub_le_comm.mp hx
  have he := ((intervalIntegral_tendsto_integral_Iic _ hi hl).neg.const_mul 4).const_add
    (observe p)
  have hz : observe p = 4 * ∫ z in Iic 0, frontN p z := by
    rw [observe,integral_congr_ae (ae_restrict_of_ae h.version.symm),integral_Iic_eq_integral_Iio]
  rw [show observe p + 4 * -(∫ z in Iic 0, frontN p z) = 0 by linarith only [hz]] at he
  exact he.congr (fun x => by rw [frontTail,anchored,intervalIntegral.integral_symm,neg_neg])

theorem tail_anti (h : Front p) : Antitone (frontTail p) :=
  antitone_of_deriv_nonpos (fun x => (h.tail_deriv x).differentiableAt) fun x => by
    rw [(h.tail_deriv x).deriv]
    linarith only [(h.interior (d-x)).1]

theorem tail_nn (h : Front p) (x : ℝ) : 0 ≤ frontTail p x :=
  le_of_tendsto h.tail_limit ((eventually_ge_atTop x).mono fun _ hx => h.tail_anti hx)

theorem R_bound (h : Front p) : frontR p ≤ observe p + 4*|d| := by
  have he := anchored_le h.diff.continuous
    (fun z => Ioo_subset_Icc_self (h.interior z)) d
  rw [frontR,frontTail,sub_zero]
  linarith only [(abs_le.mp he).2]

theorem Q_boundary (h : Front p) :
    Tendsto (fun y => (1-y)*frontQ p y) (𝓝[<] 1) (𝓝 0) := by
  let Q := frontQ p
  have hl := h.tail_limit.comp (h.Q_top.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hh : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ levels ∧ 0 < Q y :=
    (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ioo 0 1)
      fun _ hy => Ioo_subset_Ico_self hy).and (h.Q_top.eventually (eventually_gt_atTop 0))
  refine squeeze_zero' (hh.mono fun _ hy => mul_nonneg (sub_nonneg.mpr hy.1.2.le) hy.2.le) ?_ hl
  filter_upwards [hh] with y hy
  have hi := h.level_Q (levels_open hy.1)
  change 2*frontN p (d+Q y)-1 = y at hi
  have he : 2*frontN p (d-Q y) = 1-y := by
    rw [h.reflect]
    linarith only [hi]
  have hr := rate_upper (f := frontTail p) (half_lt_self hy.2)
    (continuous_iff_continuousAt.mpr fun x => (h.tail_deriv x).continuousAt).continuousOn
    (H := -4*frontN p (d-Q y)) fun x hx => ⟨_,h.tail_deriv x,by
      linarith only [h.inc (show d-Q y < d-x by linarith only [hx.2])]⟩
  change (1-y) * Q y ≤ frontTail p (Q y/2)
  rw [← he]
  linarith only [hr,h.tail_nn (Q y)]

theorem cost_limit (h : Front p) : Tendsto (frontCost p) (𝓝[<] 1) (𝓝 0) := by
  have ht := (h.tail_limit.comp h.Q_top).add (h.Q_boundary.const_mul 2)
  rw [mul_zero,zero_add] at ht
  exact ht.congr fun y => by rw [frontCost,Function.comp_apply,mul_assoc]

theorem cost_deriv (h : Front p) (hy : y ∈ openLevels) :
    HasDerivAt (frontCost p) (-2*frontQ p y) y := by
  refine (((h.tail_deriv _).comp y (h.Q_deriv hy)).fun_add
    ((((hasDerivAt_id' y).const_sub 1).const_mul 2).fun_mul (h.Q_deriv hy))).congr_deriv ?_
  rw [h.reflect]
  have he := h.level_Q hy
  unfold frontLevel at he
  linear_combination 2*frontV p y * he

theorem cost_zero (h : Front p) : frontCost p 0 = frontR p := by
  rw [frontCost,h.Q_zero,mul_zero,add_zero,frontR]

theorem cost_lower (h : Front p) (y : ℝ) : 2*(1-y)*frontQ p y ≤ frontCost p y :=
  le_add_of_nonneg_left (h.tail_nn _)

theorem cost_nn (h : Front p) (hy : y ∈ levels) : 0 ≤ frontCost p y :=
  le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy.2.le))
    (h.Q_nn hy)) (h.cost_lower y)


theorem cost_le (h : Front p) (hy : y ∈ openLevels) (a : ℝ) :
    frontCost p y ≤ frontTail p a + 2*(1-y)*a := by
  let G (x : ℝ) := frontTail p x + 2*(1-y)*x
  have hd (x : ℝ) : HasDerivAt G (2*(frontLevel p x-y)) x := by
    refine ((h.tail_deriv x).fun_add ((hasDerivAt_id' x).const_mul (2*(1-y)))).congr_deriv ?_
    rw [h.reflect,frontLevel]
    ring
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  change G (frontQ p y) ≤ G a
  rcases lt_trichotomy a (frontQ p y) with ha|ha|ha
  · have hl := rate_upper (H := 0) ha hc.continuousOn (fun z hz =>
      ⟨_,hd z,by linarith only [h.level_inc hz.2,h.level_Q hy]⟩)
    linarith
  · exact (congrArg _ ha).symm.le
  have hl := rate_lower (H := 0) ha hc.continuousOn (fun z hz =>
    ⟨_,hd z,by linarith only [h.level_inc hz.1,h.level_Q hy]⟩)
  linarith

theorem cost_upper (h : Front p) (hy : y ∈ openLevels) : frontCost p y ≤ frontR p := by
  simpa only [frontR,mul_zero,add_zero] using h.cost_le hy 0

theorem sensor_cost (h : Front p) (hy : y ∈ levels) :
    frontCost p y - 2*(1-y)*|d| ≤ observe p - floorS d := by
  rw [← h.tail_observe]
  exact sub_le_iff_le_add.mpr (h.cost_le (levels_open hy) _)

theorem sensor_eq (h : Front p) :
    frontCost p (frontZ p) - 2*(1-frontZ p)*|d| = observe p - floorS d := by
  rw [frontCost,frontZ,h.Q_level,h.tail_observe,add_sub_cancel_right]

theorem cost_eq (h : Front p) {L : ℝ → ℝ}
    (hd : ∀ y ∈ levels, HasDerivAt L (-2*frontQ p y) y)
    (hl : Tendsto L (𝓝[<] 1) (𝓝 0)) (hy : y ∈ levels) :
    frontCost p y = L y := by
  have hi : Ico y 1 ⊆ levels := Ico_subset_Ico_left hy.1
  have hn : ∀ z ∈ Ico y 1, 0 ≤ -(-2*frontQ p z) := fun z hz => by
    linarith only [h.Q_nn (hi hz)]
  have h₁ := (integrate_level_deriv hy (fun z hz => (h.cost_deriv (levels_open
    (hi hz))).neg) hn (by simpa using! h.cost_limit.neg)).2
  have h₂ := (integrate_level_deriv hy (fun z hz => (hd z (hi hz)).neg)
    hn (by simpa using! hl.neg)).2
  simpa only [Pi.neg_apply,neg_neg] using h₁.symm.trans h₂

end Front
end PeriodicFronts

