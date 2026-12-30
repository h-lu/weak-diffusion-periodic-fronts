module
public import Checks.Conventions
public import ProofInterfaces.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Physical and extended fluxes for §2.1

The scalar field is unrestricted. Extend n(1−n) by zero outside the physical
interval while constructing a solution on the ambient L¹ space. On D this is
exactly the original nonlinearity. The half-line integral and feedback are
defined on the same L¹ class as the evolution.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem l1_integrable (a : L1) : Integrable (fun x => a x) :=
  MeasureTheory.L1.integrable_coeFn a

theorem l1_norm (a : L1) : ‖a‖ = ∫ x, |a x| := by
  simp only [MeasureTheory.L1.norm_eq_integral_norm, Real.norm_eq_abs]

theorem l1_dist (a b : L1) : dist a b = ∫ x, |a x-b x| := by
  simp only [MeasureTheory.L1.dist_eq_integral_dist, Real.dist_eq]

theorem l1_restrict_bound (s : Set ℝ) (a : L1) : |∫ x in s, a x| ≤ ‖a‖ := by
  rw [l1_norm]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => abs_nonneg _)
    (l1_integrable a).abs

/-- A continuous linear observation on any measurable region, including unbounded ones. -/
def partialMass (s : Set ℝ) : L1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∫ x in s, a x
      map_add' := by
        intro a b
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add a b))]
        exact integral_add' (l1_integrable a).integrableOn (l1_integrable b).integrableOn
      map_smul' := by
        intro c a
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c a))]
        exact integral_smul c _ }
    1 (fun a => by
      change ‖∫ x in s, a x‖ ≤ 1 * ‖a‖
      rw [one_mul, Real.norm_eq_abs]
      exact l1_restrict_bound s a)

theorem partialMass_apply (s : Set ℝ) (a : L1) :
    partialMass s a = ∫ x in s, a x := rfl

theorem partialMass_dist (s : Set ℝ) (a b : L1) :
    |partialMass s a - partialMass s b| ≤ dist a b := by
  rw [← map_sub, dist_eq_norm]
  exact l1_restrict_bound _ _

theorem continuous_base (d : ℝ) : Continuous (base (d := d)) :=
  (WithLp.continuous_fst 1 (D d) Jet).comp continuous_subtype_val

theorem continuous_field (d : ℝ) : Continuous (field (d := d)) :=
  (WithLp.continuous_snd 1 L1 ℝ).comp continuous_subtype_val

theorem continuous_jet (d : ℝ) : Continuous (jet (d := d)) :=
  (WithLp.continuous_snd 1 (D d) Jet).comp continuous_subtype_val

theorem ambient_norm (q : Ambient) : ‖q‖ = ‖q.fst‖ + |q.snd| := by
  rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]

theorem ambient_dist (q r : Ambient) :
    dist q r = dist q.fst r.fst + |q.snd - r.snd| := by
  rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq]

theorem ambient_fst_le (q : Ambient) : ‖q.fst‖ ≤ ‖q‖ := by
  rw [ambient_norm]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem ambient_snd_le (q : Ambient) : |q.snd| ≤ ‖q‖ := by
  rw [ambient_norm]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem field_dist_le {d : ℝ} (q r : D d) : |field q - field r| ≤ dist q r := by
  rw [Subtype.dist_eq, ambient_dist]
  exact le_add_of_nonneg_left dist_nonneg

theorem observe_partialMass {d : ℝ} (q : D d) :
    observe q = 4 * partialMass (Iio 0) q.val.fst := by
  unfold observe
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun x hx => ?_
  simp [density, step, not_lt.mpr (le_of_lt (show x < 0 from hx))]

theorem observe_dist_fst {d : ℝ} (q r : D d) :
    |observe q - observe r| ≤ 4 * dist q.val.fst r.val.fst := by
  rw [observe_partialMass, observe_partialMass, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left (partialMass_dist _ _ _) (by norm_num)

theorem observe_dist {d : ℝ} (q r : D d) : |observe q - observe r| ≤ 4 * dist q r := by
  refine (observe_dist_fst q r).trans ?_
  rw [Subtype.dist_eq, ambient_dist]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)

theorem continuous_observe (d : ℝ) : Continuous (observe (d := d)) :=
  (LipschitzWith.of_dist_le_mul (K := 4) fun q r => by
    simpa [Real.dist_eq] using observe_dist (d := d) q r).continuous

theorem observe_nonneg {d : ℝ} (q : D d) : 0 ≤ observe q :=
  le_trans (mul_nonneg (by norm_num) (le_max_right _ _)) (observation_floor q)

/-- The physical excess norm is determined by the observation and signed mass. -/
theorem norm_excess {d : ℝ} (q : D d) : ‖q.val.fst‖ = observe q / 2 + d := by
  have hi : Integrable (fun x => |q.val.fst x| + q.val.fst x) :=
    (l1_integrable q.val.fst).abs.add (l1_integrable q.val.fst)
  have hl : (∫ x in Iio (0 : ℝ), |q.val.fst x| + q.val.fst x) =
      2 * partialMass (Iio 0) q.val.fst := by
    rw [partialMass_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae (data_range q)]
      with x hx hr
    have h : 0 ≤ q.val.fst x := by
      simpa [density, step, not_lt.mpr (le_of_lt (show x < 0 from hx))] using hr.1
    rw [abs_of_nonneg h, two_mul]
  have hr : (∫ x in Ioi (0 : ℝ), |q.val.fst x| + q.val.fst x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (data_range q)]
      with x hx hb
    have h : q.val.fst x ≤ 0 := by simpa [density, step, show 0 < x from hx] using hb.2
    simp [abs_of_nonpos h]
  have he := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hi
  rw [compl_Iic, integral_Iic_eq_integral_Iio, hl, hr,
    integral_add (l1_integrable q.val.fst).abs (l1_integrable q.val.fst), q.property.2] at he
  rw [l1_norm, observe_partialMass]
  linarith

/-- The extension is Lipschitz even across both endpoints of the physical range. -/
def mobility (n : ℝ) : ℝ := max (n * (1-n)) 0

theorem mobility_eq {n : ℝ} (h : n ∈ Icc (0 : ℝ) 1) :
    mobility n = n*(1-n) :=
  max_eq_left (mul_nonneg h.1 (sub_nonneg.mpr h.2))

theorem mobility_zero {n : ℝ} (h : n ≤ 0 ∨ 1 ≤ n) : mobility n = 0 := by
  unfold mobility
  exact max_eq_right (by rcases h with h | h <;> nlinarith)

theorem mobility_range (n : ℝ) : 0 ≤ mobility n ∧ mobility n ≤ 1/4 := by
  exact ⟨le_max_right _ _, max_le (by nlinarith [sq_nonneg (2*n-1)]) (by norm_num)⟩

theorem mobility_lip (x y : ℝ) : |mobility x - mobility y| ≤ |x-y| := by
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  have h₃ := (mobility_range x).1
  have h₄ := (mobility_range y).1
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [mobility_eq hx, mobility_eq hy,
        show x*(1-x) - y*(1-y) = (1-x-y)*(x-y) by ring, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hx.2,hy.2], by linarith [hx.1,hy.1]⟩)
    · rw [mobility_zero (show y ≤ 0 ∨ 1 ≤ y by
        simp only [mem_Icc, not_and_or, not_le] at hy
        exact hy.imp le_of_lt le_of_lt), sub_zero, abs_of_nonneg h₃, mobility_eq hx]
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h <;> nlinarith [sq_nonneg (x-1)]
  · rw [mobility_zero (show x ≤ 0 ∨ 1 ≤ x by
      simp only [mem_Icc, not_and_or, not_le] at hx
      exact hx.imp le_of_lt le_of_lt), zero_sub, abs_neg, abs_of_nonneg h₄]
    simp only [mem_Icc, not_and_or, not_le] at hx
    unfold mobility
    exact max_le (by rcases hx with h | h <;> nlinarith [sq_nonneg (y-1)]) (abs_nonneg _)

theorem mobility_cont : Continuous mobility := by unfold mobility; fun_prop

/-- L¹-valued mobility for an arbitrary signed excess coordinate. -/
theorem current_integrable (a : L1) :
    Integrable (fun x => mobility (step x + a x)) := by
    let f := fun x => mobility (step x + a x)
    have hm : Measurable f := mobility_cont.measurable.comp
      (step_measurable.add (Lp.stronglyMeasurable a).measurable)
    refine (l1_integrable a).abs.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h := mobility_lip (step x + a x) (step x)
    have hs : mobility (step x) = 0 := by unfold step; split <;> norm_num [mobility]
    simpa [Real.norm_eq_abs, f, hs] using h

def current (a : L1) : L1 := (current_integrable a).toL1 _

theorem current_ae (a : L1) :
    (current a : ℝ → ℝ) =ᵐ[volume] (fun x => mobility (step x + a x)) :=
  (current_integrable a).coeFn_toL1

theorem current_contract (a b : L1) : dist (current a) (current b) ≤ dist a b := by
  rw [l1_dist, l1_dist]
  refine integral_mono_ae ((l1_integrable _).sub (l1_integrable _)).abs
    ((l1_integrable _).sub (l1_integrable _)).abs ?_
  filter_upwards [current_ae a, current_ae b] with x ha hb
  rw [ha, hb]
  simpa using mobility_lip (step x + a x) (step x + b x)

theorem current_norm (a : L1) : ‖current a‖ ≤ ‖a‖ := by
  have h : current 0 = 0 := by
    apply Lp.ext
    filter_upwards [current_ae 0, Lp.coeFn_zero (E := ℝ) (p := 1) (μ := (volume : Measure ℝ))]
      with x hx hz
    rw [hx, hz]
    unfold step
    split <;> norm_num [mobility]
  simpa [h] using current_contract a 0



/-- The full flux inside the space derivative. -/
def advect (q : Ambient) : L1 := F q.snd • current q.fst

/-- Extension of the field right side to signed input, before division by η. -/
def drive (q : Ambient) : ℝ := beta * (R q.snd - 4 * partialMass (Iio 0) q.fst)

theorem drive_physical {d : ℝ} (q : D d) : drive q.val = feedback q := by
  rw [feedback, observe_partialMass]
  rfl

theorem advect_ae (q : Ambient) : (advect q : ℝ → ℝ) =ᵐ[volume]
    fun x => F q.snd * mobility (step x + q.fst x) := by
  filter_upwards [Lp.coeFn_smul (F q.snd) (current q.fst), current_ae q.fst] with x hx hy
  simp only [advect, hx, Pi.smul_apply, smul_eq_mul, hy]

theorem advect_physical {d : ℝ} (q : D d) : (advect q.val : ℝ → ℝ) =ᵐ[volume]
    fun x => F (field q) * (density q x * (1-density q x)) := by
  filter_upwards [advect_ae q.val, data_range q] with x hx hy
  exact hx.trans (congrArg (F (field q) * ·) (mobility_eq hy))

theorem advect_bound (q : Ambient) :
    ∀ᵐ x : ℝ, |advect q x| ≤ |F q.snd| / 4 := by
  filter_upwards [advect_ae q] with x hx
  rw [hx, abs_mul, abs_of_nonneg (mobility_range _).1]
  convert mul_le_mul_of_nonneg_left (mobility_range (step x + q.fst x)).2
    (abs_nonneg (F q.snd)) using 1
  ring

theorem advect_norm (q : Ambient) : ‖advect q‖ ≤ |F q.snd| * ‖q.fst‖ := by
  rw [advect, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (current_norm _) (abs_nonneg _)

theorem continuous_current : Continuous current :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa using current_contract a b).continuous

theorem continuous_advect : Continuous advect := by
  have h₁ := WithLp.continuous_fst 1 L1 ℝ
  have h₂ := WithLp.continuous_snd 1 L1 ℝ
  exact (continuous_const.mul h₂).smul (continuous_current.comp h₁)

theorem continuous_R : Continuous R := by unfold R; fun_prop

theorem continuous_drive : Continuous drive := by
  have h₁ := WithLp.continuous_fst 1 L1 ℝ
  have h₂ := WithLp.continuous_snd 1 L1 ℝ
  exact continuous_const.mul ((continuous_R.comp h₂).sub
    (continuous_const.mul ((partialMass (Iio 0)).continuous.comp h₁)))

theorem continuous_feedback (d : ℝ) : Continuous (feedback (d := d)) := by
  simp_rw [show feedback (d := d) = fun q => drive q.val from funext fun q =>
    (drive_physical q).symm]
  exact continuous_drive.comp continuous_subtype_val

/-- Difference of two fluxes, retaining the density and field contributions. -/
theorem advect_dist (q r : Ambient) :
    dist (advect q) (advect r) ≤
      |F q.snd| * dist q.fst r.fst + 7 * |q.snd-r.snd| * ‖r.fst‖ := by
  refine (dist_triangle _ (F q.snd • current r.fst) _).trans ?_
  unfold advect
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, ← dist_eq_norm]
  have he : |F q.snd - F r.snd| = 7 * |q.snd-r.snd| := by
    rw [F, F, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (current_contract _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (current_norm _) (by positivity))

theorem advect_lip {M : ℝ} {q r : Ambient} (hq : ‖q‖ ≤ M) (hr : ‖r‖ ≤ M) :
    dist (advect q) (advect r) ≤ 7 * M * dist q r := by
  refine (advect_dist q r).trans ?_
  have he := (ambient_snd_le q).trans hq
  have hn := (ambient_fst_le r).trans hr
  rw [ambient_dist, F, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  linarith only [mul_le_mul_of_nonneg_right he (dist_nonneg (x := q.fst) (y := r.fst)),
    mul_le_mul_of_nonneg_left hn (abs_nonneg (q.snd-r.snd))]

/-- Cubic Lipschitz bound from the exact divided difference. -/
theorem R_lip {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |R x - R y| ≤ (3 + 30*(M+1)^2) * |x-y| := by
  let a := x + 3/50
  let b := y + 3/50
  have ha : |a| ≤ M+1 := by unfold a; exact (abs_add_le _ _).trans (by norm_num; linarith)
  have hb : |b| ≤ M+1 := by unfold b; exact (abs_add_le _ _).trans (by norm_num; linarith)
  have haa := mul_self_le_mul_self (abs_nonneg a) ha
  have hbb := mul_self_le_mul_self (abs_nonneg b) hb
  rw [abs_mul_abs_self] at haa hbb
  have h : |3 - 10*(a*a+a*b+b*b)| ≤ 3 + 30*(M+1)^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]
  rw [show R x - R y = (3 - 10*(a*a+a*b+b*b)) * (x-y) by unfold R a b; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem drive_lip {M : ℝ} {q r : Ambient} (hq : ‖q‖ ≤ M) (hr : ‖r‖ ≤ M) :
    |drive q - drive r| ≤ (7 + 30*(M+1)^2) * dist q r := by
  have hs := partialMass_dist (Iio 0) q.fst r.fst
  have he := R_lip ((ambient_snd_le q).trans hq) ((ambient_snd_le r).trans hr)
  rw [ambient_dist, drive, drive, beta, abs_le]
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  have hd := dist_nonneg (x := q.fst) (y := r.fst)
  have ha := abs_nonneg (q.snd-r.snd)
  constructor <;> linarith only [hd, ha, hs₁, hs₂, he₁, he₂,
    mul_nonneg (sq_nonneg (M+1)) hd, mul_nonneg (sq_nonneg (M+1)) ha]

end PeriodicFronts
