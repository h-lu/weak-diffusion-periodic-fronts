module
public import ProofInterfaces.Passages
public import Checks.Conventions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sigmoids on the physical mass slice

Exact mass, observation and both Sobolev derivatives of the steady profile
in (3.1). Dilation is about the physical centre, while the Sobolev reference
remains centred at zero.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter Real
open scoped Topology
set_option autoImplicit false

/-- Sigmoid with inverse length k and centre b. -/
def sigmoid (k b z : ℝ) : ℝ := ref (k/2 * (z-b))

theorem sigmoid_exp (k b z : ℝ) :
    sigmoid k b z = exp (k*(z-b))/(1+exp (k*(z-b))) := by
  rw [sigmoid, ref_logistic, show 2 * (k/2 * (z-b)) = k*(z-b) by ring]

theorem sigmoid_eq (k b z : ℝ) : sigmoid k b z = 1 / (1 + exp (-k * (z-b))) := by
  rw [sigmoid_exp, neg_mul, exp_neg]
  field_simp
  ring

theorem sigmoid_bounds (k b z : ℝ) : 0 < sigmoid k b z ∧ sigmoid k b z < 1 :=
  ref_bounds _

theorem sigmoid_sym (k b x : ℝ) : sigmoid k b (b-x) = 1 - sigmoid k b (b+x) := by
  unfold sigmoid
  rw [show k/2*(b-x-b) = -(k/2*(b+x-b)) by ring, ref_sym]

theorem sigmoid_center (k b : ℝ) : sigmoid k b b = 1/2 := by
  rw [sigmoid_eq, sub_self, mul_zero, exp_zero]
  norm_num

theorem sigmoid_cont (k b : ℝ) : Continuous (sigmoid k b) :=
  ref_cont.comp (continuous_const.mul (continuous_id'.sub continuous_const))

theorem sigmoid_hasDerivAt (k b x : ℝ) : HasDerivAt (sigmoid k b)
    (k * sigmoid k b x * (1 - sigmoid k b x)) x := by
  have h := (hasDeriv_ref _).comp x (((hasDerivAt_id' x).sub_const b).const_mul (k/2))
  refine h.congr_deriv ?_
  unfold refD sigmoid
  ring

theorem sigmoid_deriv (k b : ℝ) :
    deriv (sigmoid k b) = fun x => k/2 * refD (k/2 * (x-b)) := by
  funext x
  rw [(sigmoid_hasDerivAt k b x).deriv]
  unfold refD sigmoid
  ring

theorem sigmoid_deriv_hasDerivAt (k b x : ℝ) : HasDerivAt (deriv (sigmoid k b))
    (k * (1 - 2 * sigmoid k b x) * deriv (sigmoid k b) x) x := by
  have he : deriv (sigmoid k b) = fun z => k * sigmoid k b z * (1 - sigmoid k b z) :=
    funext fun z => (sigmoid_hasDerivAt k b z).deriv
  rw [he]
  have h := sigmoid_hasDerivAt k b x
  exact ((h.const_mul k).fun_mul (h.const_sub 1)).congr_deriv (by ring)

theorem sigmoid_deriv2 (k b : ℝ) :
    deriv (deriv (sigmoid k b)) = fun x => (k/2)^2 * refDD (k/2 * (x-b)) := by
  funext x
  rw [(sigmoid_deriv_hasDerivAt k b x).deriv, sigmoid_deriv]
  unfold refDD sigmoid
  ring

theorem sigmoid_smooth (k b : ℝ) : ContDiff ℝ 2 (sigmoid k b) := by
  change ContDiff ℝ (1+1) _
  rw [contDiff_succ_iff_deriv, contDiff_one_iff_deriv]
  refine ⟨fun x => (sigmoid_hasDerivAt k b x).differentiableAt, by simp,
    fun x => (sigmoid_deriv_hasDerivAt k b x).differentiableAt, ?_⟩
  rw [sigmoid_deriv2]
  exact continuous_const.mul (refDD_cont.comp
    (continuous_const.mul (continuous_id'.sub continuous_const)))

theorem sigmoid_left {k : ℝ} (hk : 0 < k) (b : ℝ) : Tendsto (sigmoid k b) atBot (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x - b) atBot atBot :=
    tendsto_atBot_add_const_right _ (-b) tendsto_id
  have hl := tendsto_exp_atBot.comp (ht.const_mul_atBot hk)
  simp_rw [show sigmoid k b = _ from funext (sigmoid_exp k b)]
  simpa [Function.comp_def, Pi.div_def] using hl.div (hl.const_add 1) (by norm_num)

theorem sigmoid_right {k : ℝ} (hk : 0 < k) (b : ℝ) : Tendsto (sigmoid k b) atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => x - b) atTop atTop :=
    tendsto_atTop_add_const_right _ (-b) tendsto_id
  have hl := tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  rw [funext (sigmoid_eq k b)]
  simpa [Function.comp_def, Pi.div_def] using
    (tendsto_const_nhds (x := (1 : ℝ))).div (hl.const_add 1) (by norm_num)

/-- The width has no effect on the integral excess. -/
theorem sigmoid_mass {k : ℝ} (hk : 0 < k) (b : ℝ) :
    Integrable (fun x => sigmoid k b x - step x) ∧
    (∫ x, sigmoid k b x - step x) = -b := by
  let g := fun x => ref x - step x
  have ha : 0 < k / 2 := by positivity
  have hi := ((integrable_comp_mul_left_iff g ha.ne').mpr ref_excess_integrable).comp_sub_right b
  have he : (fun x => sigmoid k b x - step x) =
      (fun x => g (k/2 * (x-b))) + (fun x => step (x-b) - step x) := by
    funext x
    have hs : step (k/2 * (x-b)) = step (x-b) := by
      simp only [step, mul_pos_iff_of_pos_left ha]
    simp only [Pi.add_apply, g, hs, sigmoid]
    ring
  rw [he, integral_add' hi (step_integrable b), step_mass,
    integral_sub_right_eq_self (fun x => g (k/2 * x)), Measure.integral_comp_mul_left g,
    show (∫ x, g x) = 0 from ref_mass, smul_zero, zero_add]
  exact ⟨hi.add (step_integrable b), rfl⟩

theorem sigmoid_halfline {k : ℝ} (hk : 0 < k) (b : ℝ) :
    (∫ x in Iio (0 : ℝ), sigmoid k b x) = log (1 + exp (-k*b))/k := by
  let f := fun x => log (1 + exp (k * (x-b))) / k
  have hf : ∀ x, HasDerivAt f (sigmoid k b x) x := by
    intro x
    have h := (((hasDerivAt_id' x).sub_const b).const_mul k).exp
    rw [sigmoid_exp]
    exact (((h.const_add 1).log (by positivity)).div_const k).congr_deriv (by field_simp)
  have hi : IntegrableOn (sigmoid k b) (Iic 0) := by
    refine (sigmoid_mass hk b).1.integrableOn.congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [step, not_lt.mpr (show x ≤ 0 from hx)]
  have ht : Tendsto (fun x : ℝ => x - b) atBot atBot :=
    tendsto_atBot_add_const_right _ (-b) tendsto_id
  have hl := tendsto_exp_atBot.comp (ht.const_mul_atBot hk)
  have hl' : Tendsto f atBot (𝓝 0) := by
    simpa [f, Function.comp_def] using ((hl.const_add 1).log (by norm_num)).div_const k
  rw [← integral_Iic_eq_integral_Iio,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hf x) hi hl', sub_zero]
  simp [f]

/-- Physical observation, including the extra mass when the centre is negative. -/
theorem sigmoid_sensor {d k : ℝ} (hk : 0 < k) {q : D d}
    (hn : density q =ᵐ[volume] sigmoid k d) :
    observe q = floorS d + 4 / k * log (1 + exp (-k*|d|)) := by
  rw [observe, integral_congr_ae (ae_restrict_of_ae hn), sigmoid_halfline hk, floorS]
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right (by linarith : -d ≤ 0), abs_of_nonneg hd]
    ring
  · have he : 1 + exp (-k*d) = exp (-k*d) * (1 + exp (-k * -d)) := by
      rw [mul_add, ← exp_add, show -k*d + -k * -d = 0 by ring, exp_zero]
      ring
    rw [max_eq_left (by linarith : 0 ≤ -d), abs_of_nonpos hd, he,
      log_mul (by positivity) (by positivity), log_exp]
    field_simp


/-- Dilation and translation of a continuous L² function on the line. -/
theorem memL2_dilate {f : ℝ → ℝ} (hc : Continuous f) (hf : MemLp f 2 volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (fun x => f (a * (x-b))) 2 volume := by
  have hm : Continuous (fun x => f (a * (x-b))) :=
    hc.comp (continuous_const.mul (continuous_id'.sub continuous_const))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact ((integrable_comp_mul_left_iff (fun x => f x ^ 2) ha).mpr
    ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp hf)).comp_sub_right b

theorem sigmoid_deriv_mem {k : ℝ} (hk : 0 < k) (b : ℝ) :
    MemLp (deriv (sigmoid k b)) 2 volume := by
  rw [sigmoid_deriv]
  exact (memL2_dilate refD_cont refD_mem (by positivity) b).const_mul (k/2)

theorem sigmoid_deriv2_mem {k : ℝ} (hk : 0 < k) (b : ℝ) :
    MemLp (deriv (deriv (sigmoid k b))) 2 volume := by
  rw [sigmoid_deriv2]
  exact (memL2_dilate refDD_cont refDD_mem (by positivity) b).const_mul ((k/2)^2)

/-- The zeroth Sobolev coordinate exists for every physical datum. -/
theorem density_sub_ref_mem {d : ℝ} (q : D d) :
    MemLp (fun x => density q x - ref x) 2 volume := by
  have hi : Integrable (fun x => density q x - ref x) := by
    refine ((excess_integrable q).sub ref_excess_integrable).congr ?_
    exact Eventually.of_forall fun x => by simp
  rw [memLp_two_iff_integrable_sq hi.aestronglyMeasurable]
  refine hi.abs.mono' (hi.aestronglyMeasurable.pow 2) ?_
  filter_upwards [data_range q] with z hz
  obtain ⟨h₁,h₂⟩ := ref_bounds z
  have h : |density q z - ref z| ≤ 1 := abs_le.mpr
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) h

/-- Lift any physical profile with two classical square-integrable derivatives
to the frozen weak graph. -/
theorem lift_smooth {d : ℝ} {q : D d} {n : ℝ → ℝ} (hq : density q =ᵐ[volume] n)
    (hn : ContDiff ℝ 2 n) (hv : MemLp (deriv n) 2 volume)
    (hw : MemLp (deriv (deriv n)) 2 volume) : ∃ x : X d, base x = q := by
  let u := fun z => n z - ref z
  let v := fun z => deriv n z - refD z
  let w := fun z => deriv (deriv n) z - refDD z
  have hu : MemLp u 2 volume := (density_sub_ref_mem q).ae_eq
    (hq.sub (EventuallyEq.refl _ ref))
  have hv' : MemLp v 2 volume := hv.sub refD_mem
  have hw' : MemLp w 2 volume := hw.sub refDD_mem
  have h₁ : ContDiff ℝ 1 (deriv n) := hn.deriv'
  have h₂ : Continuous (deriv (deriv n)) := h₁.continuous_deriv (by norm_num)
  refine (regular_iff q).mpr ⟨_, _, _, hu.coeFn_toLp.trans (hq.symm.sub (EventuallyEq.refl _ ref)),
    weak_of_deriv hu hv' ?_ (h₁.continuous.sub refD_cont),
    weak_of_deriv hv' hw' ?_ (h₂.sub refDD_cont)⟩
  · exact fun z => (hn.differentiable (by norm_num) z).hasDerivAt.fun_sub (hasDeriv_ref z)
  · exact fun z => (h₁.differentiable (by norm_num) z).hasDerivAt.fun_sub (hasDeriv_refD z)

/-- Every positive width is represented in X, with the displayed field. -/
theorem sigmoid_state {k : ℝ} (hk : 0 < k) (d E : ℝ) :
    ∃ x : X d, density (base x) =ᵐ[volume] sigmoid k d ∧ field (base x) = E := by
  obtain ⟨q, hq, he⟩ := (data_iff (d := d) (sigmoid k d) E).mpr
    ⟨Eventually.of_forall fun z =>
      ⟨(sigmoid_bounds _ _ z).1.le, (sigmoid_bounds _ _ z).2.le⟩, sigmoid_mass hk d⟩
  obtain ⟨x, hx⟩ := lift_smooth hq (sigmoid_smooth k d)
    (sigmoid_deriv_mem hk d) (sigmoid_deriv2_mem hk d)
  exact ⟨x, hx.symm ▸ hq, hx.symm ▸ he⟩

end PeriodicFronts
