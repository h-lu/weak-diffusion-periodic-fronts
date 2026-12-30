module
public import Solutions.Restart
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian averages of bounded data and the heat generator

Write the Gaussian expectation at scale r with a fixed probability density.
The first derivative in r uses one Gaussian moment. Integration by parts
then gives the generator ε∂ₓₓ after the substitution r = √t.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε t C D H : ℝ} {f g h : ℝ → ℝ}

def average (ε : ℝ) (f : ℝ → ℝ) (r x : ℝ) :=
  ∫ z, kernel ε 1 z * f (x-r*z)

theorem average_zero (hε : 0 < ε) (f : ℝ → ℝ) (x : ℝ) : average ε f 0 x = f x := by
  simp only [average, zero_mul, sub_zero, integral_mul_const, heat_mass hε one_pos, one_mul]

theorem average_eq (hε : 0 < ε) (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    average ε f (√t) x = sweep (kernel ε t) f x := by
  have hs := sqrt_pos.mpr ht
  have he := Measure.integral_comp_mul_left (fun z => kernel ε t z * f (x-z)) (√t)
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at he
  rw [sweep_comm, sweep]
  simp only [average, ← heat_rescale hε ht, mul_assoc, integral_const_mul, he,
    mul_inv_cancel_left₀ hs.ne']
  simp_rw [mul_comm (f _)]

theorem continuous_average (hε : 0 < ε) (hf : Continuous f) (hb : ∀ y, |f y| ≤ C)
    (x : ℝ) : Continuous (fun r => average ε f r x) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r z => kernel ε 1 z * f (x-r*z)) (f := fun z => kernel ε 1 z * f (x-r*z))
    (fun z => |kernel ε 1 z| * C) (Eventually.of_forall fun _ => ?_) ?_
    ((heat_int hε one_pos).abs.mul_const _) ?_
  · exact ((heat_cont ε 1).mul
      (hf.comp (continuous_const.sub (continuous_const.mul continuous_id')))).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · refine Eventually.of_forall fun z => ?_
    exact (continuous_const (y := kernel ε 1 z) |>.mul (hf.comp
      ((continuous_const (y := x)).sub (continuous_id'.mul (continuous_const (y := z)))))).tendsto r

theorem bounded_product {k : ℝ → ℝ} (hk : Integrable k) (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ C) (r x : ℝ) :
    Integrable (fun z => k z * f (x-r*z)) := by
  refine hk.mul_bdd (c := C) (by fun_prop) ?_
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _

theorem average_deriv (hε : 0 < ε) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : Continuous g) (hb : ∀ y, |f y| ≤ C) (hd : ∀ y, |g y| ≤ D) (r x : ℝ) :
    HasDerivAt (fun v => average ε f v x) (∫ z, -(z * kernel ε 1 z) * g (x-r*z)) r := by
  have hc := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v z => kernel ε 1 z * f (x-v*z))
    (F' := fun v z => -(z * kernel ε 1 z) * g (x-v*z))
    (x₀ := r) (bound := fun z => |z * kernel ε 1 z| * D) univ_mem
    (Eventually.of_forall fun v => (bounded_product (heat_int hε one_pos) hc hb v x).1)
    (bounded_product (heat_int hε one_pos) hc hb r x) ?_ ?_
    ((heat_moment_int hε one_pos).abs.mul_const _) ?_).2
  · have h₁ := heat_cont ε 1
    fun_prop
  · refine Eventually.of_forall fun z v _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)
  · refine Eventually.of_forall fun z v _ => ?_
    have he := ((hf _).comp v (((hasDerivAt_id' v).mul_const z).const_sub x)).const_mul
      (kernel ε 1 z)
    convert he using 1
    · rfl
    · ring

theorem average_parts (hε : 0 < ε) (hg : ∀ y, HasDerivAt g (h y) y)
    (hh : Continuous h) (hd : ∀ y, |g y| ≤ D) (hh' : ∀ y, |h y| ≤ H) (r x : ℝ) :
    (∫ z, -(z * kernel ε 1 z) * g (x-r*z)) = (2*ε*r) * average ε h r x := by
  have hc := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have hv : ∀ z, HasDerivAt (fun z => g (x-r*z)) (-(r*h (x-r*z))) z := by
    intro z
    convert (hg _).comp z (((hasDerivAt_id' z).const_mul r).const_sub x) using 1
    · rfl
    · ring
  have hi : Integrable (fun z => kernel ε 1 z * -(r*h (x-r*z))) := by
    have he := (bounded_product (heat_int hε one_pos) hh hh' r x).const_mul (-r)
    simpa only [neg_mul, mul_left_comm (kernel ε 1 _), mul_neg] using he
  have hp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := kernel ε 1) (u' := kernelX ε 1) (v := fun z => g (x-r*z))
    (v' := fun z => -(r*h (x-r*z))) (fun z _ => gaussian_slope _ _ z) (fun z _ => hv z)
    hi (bounded_product (heatX_int hε one_pos) hc hd r x)
    (bounded_product (heat_int hε one_pos) hc hd r x)
  have he : ∀ z, -(z * kernel ε 1 z) * g (x-r*z) =
      2*ε * (kernelX ε 1 z * g (x-r*z)) := by
    intro z
    rw [kernelX]
    field_simp
  simp_rw [he]
  have hp' := congrArg Neg.neg hp
  rw [neg_neg] at hp'
  rw [integral_const_mul, ← hp', ← integral_neg, average,
    ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; ring)


theorem heat_generator (hε : 0 < ε) (ht : 0 < t)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (h y) y) (hh : Continuous h)
    (hb : ∀ y, |f y| ≤ C) (hd : ∀ y, |g y| ≤ D) (hh' : ∀ y, |h y| ≤ H) (x : ℝ) :
    HasDerivAt (fun a => average ε f (√a) x) (ε * average ε h (√t) x) t := by
  have hc := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have he := average_deriv hε hf hc hb hd (√t) x
  rw [average_parts hε hg hh hd hh'] at he
  have hu := he.comp t (Real.hasDerivAt_sqrt ht.ne')
  rw [show (2*ε*√t * average ε h (√t) x) * (1 / (2*√t)) = ε * average ε h (√t) x by
    field_simp] at hu
  exact hu

theorem heat_generator_integral (hε : 0 < ε) (ht : 0 < t)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (h y) y) (hh : Continuous h)
    (hb : ∀ y, |f y| ≤ C) (hd : ∀ y, |g y| ≤ D) (hh' : ∀ y, |h y| ≤ H) (x : ℝ) :
    (∫ r in Ioo 0 t, ε * sweep (kernel ε (t-r)) h x) =
      sweep (kernel ε t) f x - f x := by
  have hc := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have hi := (continuous_const (y := ε)).mul
    ((continuous_average hε hh hh' x).comp continuous_sqrt)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun a => average ε f (√a) x) ht.le
    ((continuous_average hε hc hb x).comp continuous_sqrt).continuousOn
    (fun _ hr => heat_generator hε hr.1 hf hg hh hb hd hh' x) (hi.intervalIntegrable 0 t)
  rw [sqrt_zero, average_zero hε, average_eq hε ht, intervalIntegral.integral_of_le ht.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  rw [← he, reverse_time ht.le (fun r => ε * sweep (kernel ε r) h x)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [average_eq hε hr.1]


theorem ref_abs (x : ℝ) : |ref x| ≤ 1 := by
  rw [abs_of_pos (ref_bounds x).1]
  exact (ref_bounds x).2.le

theorem refD_abs (x : ℝ) : |refD x| ≤ 1/2 := by
  obtain ⟨hx,hx'⟩ := ref_bounds x
  rw [refD, abs_le]
  constructor <;> nlinarith [sq_nonneg (ref x - 1/2)]

theorem refDD_abs (x : ℝ) : |refDD x| ≤ 1 := by
  obtain ⟨hx,hx'⟩ := ref_bounds x
  rw [refDD, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity)
    (abs_le.mpr ⟨by linarith, by linarith⟩)).trans (by linarith [refD_abs x])

theorem sweep_refSource (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    sweep (kernel ε t) (refSource ε) x = ε * average ε refDD (√t) x := by
  rw [sweep_congr (EventuallyEq.refl _ _) (refSource_ae ε), ref_second,
    average_eq hε ht, sweep, sweep, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)

theorem refSource_time_int (hε : 0 < ε) (t : ℝ) (x : ℝ) :
    IntegrableOn (fun r => sweep (kernel ε (t-r)) (refSource ε) x) (Ioo 0 t) := by
  have hc := continuous_const (y := ε) |>.mul
    ((continuous_average hε refDD_cont refDD_abs x).comp ((continuous_const (y := t)).sub continuous_id').sqrt)
  exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun _ hr => (sweep_refSource hε (sub_pos.mpr hr.2) x).symm) measurableSet_Ioo

theorem refSource_time (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    (∫ r in Ioo 0 t, sweep (kernel ε (t-r)) (refSource ε) x) =
      sweep (kernel ε t) ref x - ref x := by
  rw [← heat_generator_integral hε ht hasDeriv_ref hasDeriv_refD refDD_cont
    ref_abs refD_abs refDD_abs]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [sweep_refSource hε (sub_pos.mpr hr.2), average_eq hε (sub_pos.mpr hr.2)]

end PeriodicFronts
