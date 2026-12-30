module
public import Checks.Spaces
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Nonempty domains at every mass

The shifted step is a rough physical datum. The shifted reference is a regular
datum. Neither construction uses any assertion about time evolution.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

private theorem step_diff (d : ℝ) :
    (fun x => step (x - d) - step x) =
      (Ioc d 0).indicator (1 : ℝ → ℝ) - (Ioc 0 d).indicator 1 := by
  funext x
  simp only [step, sub_pos, Pi.sub_apply, indicator, mem_Ioc, Pi.one_apply]
  by_cases hd : d < x <;> by_cases hx : 0 < x <;>
    simp [hd, hx, ← not_lt]

private theorem interval_one (a b : ℝ) :
    Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (measure_Ioc_lt_top.ne)

theorem step_integrable (d : ℝ) : Integrable (fun x => step (x - d) - step x) := by
  rw [step_diff]
  exact (interval_one d 0).sub (interval_one 0 d)

theorem step_mass (d : ℝ) : (∫ x, step (x - d) - step x) = -d := by
  rw [step_diff, integral_sub' (interval_one d 0) (interval_one 0 d),
    integral_indicator_one measurableSet_Ioc, integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc, Real.volume_real_Ioc]
  rcases le_total 0 d with h | h
  · rw [max_eq_right (by linarith : 0 - d ≤ 0), max_eq_left (by linarith : 0 ≤ d - 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ 0 - d), max_eq_right (by linarith : d - 0 ≤ 0)]
    ring

/-- A discontinuous initial profile for any displacement and any real field. -/
theorem step_data (d E : ℝ) :
    ∃ q : D d, density q =ᵐ[volume] (fun x => step (x - d)) ∧ field q = E := by
  refine (data_iff _ _).mpr ⟨Eventually.of_forall ?_, step_integrable d, step_mass d⟩
  intro x
  simp only [step, mem_Icc]
  split <;> norm_num

theorem ref_logistic (x : ℝ) : ref x = Real.exp (2 * x) / (1 + Real.exp (2 * x)) := by
  rw [ref, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    two_mul, Real.exp_add]
  have h := Real.exp_pos x
  field_simp
  ring

theorem ref_sym (x : ℝ) : ref (-x) = 1 - ref x := by
  simp only [ref, Real.tanh_neg]
  ring

theorem ref_bounds (x : ℝ) : 0 < ref x ∧ ref x < 1 := by
  rw [ref_logistic]
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

theorem ref_upper (x : ℝ) : ref x ≤ Real.exp (2 * x) := by
  rw [ref_logistic]
  exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- N′ in terms of the flux. -/
def refD (x : ℝ) := 2 * ref x * (1 - ref x)

/-- N″ in the extra source term of the mild equation. -/
def refDD (x : ℝ) := 2 * refD x * (1 - 2 * ref x)

theorem hasDeriv_ref (x : ℝ) : HasDerivAt ref (refD x) x := by
  have he := ((hasDerivAt_id' x).const_mul (2 : ℝ)).exp
  have hg := he.div (he.const_add 1) (by positivity)
  have hf : ref = fun z => Real.exp (2 * z) / (1 + Real.exp (2 * z)) := funext ref_logistic
  rw [refD, hf]
  exact hg.congr_deriv (by field_simp)

theorem hasDeriv_refD (x : ℝ) : HasDerivAt refD (refDD x) x := by
  have h := hasDeriv_ref x
  apply ((h.const_mul 2).mul (h.const_sub 1)).congr_deriv
  unfold refDD
  ring

theorem ref_second : deriv (deriv ref) = refDD := by
  rw [show deriv ref = refD from funext fun x => (hasDeriv_ref x).deriv]
  exact funext fun x => (hasDeriv_refD x).deriv

theorem ref_cont : Continuous ref :=
  continuous_iff_continuousAt.mpr fun x => (hasDeriv_ref x).continuousAt

theorem refD_cont : Continuous refD :=
  continuous_iff_continuousAt.mpr fun x => (hasDeriv_refD x).continuousAt

theorem refDD_cont : Continuous refDD :=
  (continuous_const.mul refD_cont).mul (continuous_const.sub (continuous_const.mul ref_cont))

theorem ref_excess_integrable : Integrable (fun x => ref x - step x) := by
  have hm : Measurable (fun x => ref x - step x) := ref_cont.measurable.sub step_measurable
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [Real.norm_eq_abs, step, ite_eq_right (not_lt_of_ge (show x ≤ 0 from hx)), sub_zero,
      abs_of_pos (ref_bounds x).1]
    exact ref_upper x
  · refine (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, step, ite_eq_left (show 0 < x from hx),
      abs_of_neg (sub_neg.mpr (ref_bounds x).2), neg_sub, ← ref_sym, neg_mul, ← mul_neg]
    exact ref_upper (-x)

theorem ref_mass : (∫ x, ref x - step x) = 0 := by
  let g := fun x => ref x - step x
  have h : (fun x => g (-x)) =ᵐ[volume] (fun x => -g x) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [g, ref_sym, step, h, not_lt.mpr h.le]
    · simp [g, ref_sym, step, h, not_lt.mpr h.le]
  have he := integral_congr_ae h
  rw [integral_neg_eq_self g volume, integral_neg] at he
  change (∫ x, g x) = 0
  linarith

theorem ref_shift (d : ℝ) :
    Integrable (fun x => ref (x - d) - step x) ∧ (∫ x, ref (x - d) - step x) = -d := by
  have he : (fun x => ref (x - d) - step x) =
      (fun x => ref (x - d) - step (x - d)) + (fun x => step (x - d) - step x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  have hi := ref_excess_integrable.comp_sub_right d
  rw [he, integral_add' hi (step_integrable d)]
  rw [integral_sub_right_eq_self (fun x => ref x - step x), ref_mass, step_mass, zero_add]
  exact ⟨hi.add (step_integrable d), rfl⟩

private theorem bounded_square {f : ℝ → ℝ} (h : Integrable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr ?_
  refine (h.abs.const_mul C).mono' (h.aestronglyMeasurable.pow 2) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)

private theorem deriv_decay (x : ℝ) : |refD x| ≤ 2 * |ref x - step x| := by
  obtain ⟨hp, hm⟩ := ref_bounds x
  rw [refD, abs_of_pos (by positivity)]
  by_cases h : 0 < x
  · rw [step, ite_eq_left h, abs_of_neg (sub_neg.mpr hm)]
    nlinarith [sq_nonneg (1 - ref x)]
  · rw [step, ite_eq_right h, sub_zero, abs_of_pos hp]
    nlinarith

private theorem deriv2_decay (x : ℝ) : |refDD x| ≤ 2 * |refD x| := by
  obtain ⟨hp, hm⟩ := ref_bounds x
  rw [refDD, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem refD_mem : MemLp refD 2 volume := by
  have hi : Integrable refD :=
    (ref_excess_integrable.abs.const_mul 2).mono' refD_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact deriv_decay x)
  refine bounded_square hi 2 ?_
  intro x
  obtain ⟨hp, hm⟩ := ref_bounds x
  exact (deriv_decay x).trans (mul_le_of_le_one_right (by norm_num) (abs_le.mpr (by
    unfold step
    split <;> constructor <;> linarith)))

theorem refDD_mem : MemLp refDD 2 volume := by
  refine (refD_mem.const_mul (2 : ℝ)).of_le refDD_cont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    deriv2_decay x

/-- Integration by parts identifies a smooth derivative with the tested weak one. -/
theorem weak_of_deriv {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) :
    WeakDx (hf.toLp f) (hg.toLp g) := by
  have hfc := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  intro φ hφ hk
  have e₀ : (fun x => φ x * hg.toLp g x) =ᵐ[volume] (fun x => φ x * g x) :=
    (EventuallyEq.refl _ _).mul hg.coeFn_toLp
  have e₁ : (fun x => deriv φ x * hf.toLp f x) =ᵐ[volume] (fun x => deriv φ x * f x) :=
    (EventuallyEq.refl _ _).mul hf.coeFn_toLp
  rw [integral_congr_ae e₀, integral_congr_ae e₁]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt) (fun x _ => h x)
    (hφ.continuous.mul hc |>.integrable_of_hasCompactSupport hk.mul_right)
    ((hφ.continuous_deriv (by simp)).mul hfc |>.integrable_of_hasCompactSupport hk.deriv.mul_right)
    (hφ.continuous.mul hfc |>.integrable_of_hasCompactSupport hk.mul_right)

private theorem shift_deriv {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (d x : ℝ) :
    HasDerivAt (fun z => f (z - d) - f z) (g (x - d) - g x) x := by
  have ht := (h (x - d)).comp x ((hasDerivAt_id' x).sub_const d)
  simpa only [Function.comp_def, mul_one] using ht.fun_sub (h x)

/-- The whole regular slice is nonempty for every real displacement, independently
of the scalar field. This is a statement about data, with no PDE assumption. -/
theorem smooth_data (d E : ℝ) :
    ∃ x : X d, density (base x) =ᵐ[volume] (fun z => ref (z - d)) ∧ field (base x) = E := by
  have hb : ∀ᵐ z : ℝ, ref (z - d) ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun z => ⟨(ref_bounds _).1.le, (ref_bounds _).2.le⟩
  obtain ⟨q, hq, hE⟩ := (data_iff (d := d) (fun z => ref (z - d)) E).mpr ⟨hb, ref_shift d⟩
  let u := fun z => ref (z - d) - ref z
  let v := fun z => refD (z - d) - refD z
  let w := fun z => refDD (z - d) - refDD z
  have hi : Integrable u := by
    refine ((ref_shift d).1.sub ref_excess_integrable).congr ?_
    refine Eventually.of_forall fun z => ?_
    simp [u]
  have hu : MemLp u 2 volume := bounded_square hi 1 (by
    intro z
    obtain ⟨ha, hb'⟩ := ref_bounds (z - d)
    obtain ⟨hc, hd⟩ := ref_bounds z
    unfold u
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hv : MemLp v 2 volume :=
    (refD_mem.comp_measurePreserving (measurePreserving_sub_right volume d)).sub refD_mem
  have hw : MemLp w 2 volume :=
    (refDD_mem.comp_measurePreserving (measurePreserving_sub_right volume d)).sub refDD_mem
  have h₀ : (hu.toLp u : ℝ → ℝ) =ᵐ[volume] (fun z => density q z - ref z) :=
    hu.coeFn_toLp.trans (hq.symm.sub (EventuallyEq.refl _ _))
  have h₁ := weak_of_deriv hu hv (shift_deriv hasDeriv_ref d)
    ((refD_cont.comp (continuous_id'.sub continuous_const)).sub refD_cont)
  have h₂ := weak_of_deriv hv hw (shift_deriv hasDeriv_refD d)
    ((refDD_cont.comp (continuous_id'.sub continuous_const)).sub refDD_cont)
  obtain ⟨x, hx⟩ := (regular_iff q).mpr ⟨_, _, _, h₀, h₁, h₂⟩
  exact ⟨x, by rw [hx]; exact hq, by rw [hx]; exact hE⟩

end PeriodicFronts
