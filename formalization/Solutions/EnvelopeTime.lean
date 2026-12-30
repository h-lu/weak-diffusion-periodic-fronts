module
public import Solutions.PeriodicRanges
public import ProofInterfaces.Attraction
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time integral of the actual spatial envelope

Integrate the minimum on either side of its switching time. The product
integrability argument below uses the first moment of the input, not a
uniform bound on the position of its support.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology ENNReal
set_option autoImplicit false
variable {d ν rate c t s L p : ℝ}

theorem cap_integral (hc : 0 ≤ c) (hr : 0 < rate) :
    IntegrableOn (fun t => min 1 (exp (c - rate*t))) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), min 1 (exp (c - rate*t))) = (1+c)/rate := by
  let a := c/rate
  have ha : 0 ≤ a := div_nonneg hc hr.le
  let f := fun t => min 1 (exp (c - rate*t))
  have hl : EqOn f (fun _ => (1 : ℝ)) (Ioc 0 a) := by
    intro t ht
    exact min_eq_left (one_le_exp_iff.mpr (sub_nonneg.mpr ((le_div_iff₀' hr).mp ht.2)))
  have hu : EqOn f (fun t => exp c * exp (-rate*t)) (Ioi a) := by
    intro t ht
    have he := (div_lt_iff₀' hr).mp ht
    dsimp only [f]
    rw [min_eq_right (exp_le_one_iff.mpr (sub_nonpos.mpr he.le)),
      ← exp_add,neg_mul,sub_eq_add_neg]
  have hi : IntegrableOn f (Ioc 0 a) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun hl.symm measurableSet_Ioc
  have hj : IntegrableOn f (Ioi a) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a).const_mul (exp c))
      hu.symm
      measurableSet_Ioi
  change IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) = _
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  refine ⟨hi.union hj,?_⟩
  have hdis : Disjoint (Ioc 0 a) (Ioi a) :=
    disjoint_left.mpr fun t ht ht' => not_lt.mpr ht.2 ht'
  rw [setIntegral_union hdis
    measurableSet_Ioi hi hj, setIntegral_congr_fun measurableSet_Ioc hl, setIntegral_const,
    volume_real_Ioc,sub_zero,max_eq_left ha,smul_eq_mul,mul_one,
    setIntegral_congr_fun measurableSet_Ioi hu,integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hr) a]
  rw [← mul_div_assoc,mul_neg,← exp_add, show c + -rate*a = 0 by unfold a; field_simp; ring,
    exp_zero]
  unfold a
  ring

theorem moment_meas (d p : ℝ) : Measurable (moment d p) :=
  ((continuous_const.add (continuous_id'.sub continuous_const).abs).rpow_const
    (fun _ => Or.inl (by positivity : 1+|_ - d| ≠ (0 : ℝ)))).measurable

theorem moment_pos (d p z : ℝ) : 0 < moment d p z := by unfold moment; positivity

theorem moment_one_le (d : ℝ) (hp : 0 ≤ p) (z : ℝ) : 1 ≤ moment d p z :=
  one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) hp

theorem moment_int {x y : X d} (h : weighted (moment d p) x y < ⊤) :
    Integrable (fun z => moment d p z * |deltaN x y z|) :=
  (weighted_finite (moment_meas d p) (fun z => (moment_pos d p z).le) x y).mp h

theorem tail_nonneg (ν rate t : ℝ) (x y : X d) (z : ℝ) : 0 ≤ tail ν rate t x y z :=
  mul_nonneg (le_min zero_le_one (exp_pos _).le) (abs_nonneg _)

theorem envelope_nonneg (ν rate t : ℝ) (x y : X d) : 0 ≤ envelope ν rate t x y :=
  add_nonneg (mul_nonneg (exp_pos _).le (hDist_nonneg _ _))
    (integral_nonneg (tail_nonneg _ _ _ _ _))

theorem envelope_antitone (ν : ℝ) (hr : 0 < rate) (x y : X d) :
    Antitone (fun t => envelope ν rate t x y) := by
  intro t s ht
  refine add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hDist_nonneg _ _))
    (integral_mono (tail_integrable _ _ _ x y) (tail_integrable _ _ _ x y) ?_)
  · exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hr.le)
  intro z
  unfold tail
  gcongr

theorem envelope_le_dist (hν : 0 < ν) (hr : 0 < rate) (x y : X d) (ht : 0 ≤ t) :
    envelope ν rate t x y ≤ dist x y :=
  (envelope_antitone ν hr x y ht).trans (envelope_initial hν.le _ x y).le

theorem tail_prod_int (hν : 0 < ν) (hr : 0 < rate) (x y : X d)
    (hw : weighted (moment d 1) x y < ⊤) :
    Integrable (fun p : ℝ × ℝ => tail ν rate p.1 x y p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (fun z => |deltaN x y z|) :=
    continuous_abs.measurable.comp ((density_measurable (base x)).sub (density_measurable (base y)))
  have hc : Continuous (fun p : ℝ × ℝ => min 1 (exp (ν * |p.2-d| - rate*p.1))) := by fun_prop
  refine (integrable_prod_iff' (hc.measurable.mul
    (hm.comp measurable_snd)).aestronglyMeasurable).mpr ?_
  constructor
  · exact Eventually.of_forall fun z => ((cap_integral
      (mul_nonneg hν.le (abs_nonneg (z-d))) hr).1.mul_const |deltaN x y z|)
  have hi : Integrable (fun z => |deltaN x y z|) :=
    (difference_integrable (base x) (base y)).abs
  refine (((hi.const_mul (1-ν)).add ((moment_int hw).const_mul ν)).div_const rate).congr
    (Eventually.of_forall fun z => ?_)
  change _ = ∫ t in Ioi (0 : ℝ), ‖tail ν rate t x y z‖
  simp only [Pi.add_apply,Real.norm_eq_abs,show ∀ t, |tail ν rate t x y z| = tail ν rate t x y z from
    fun t => abs_of_nonneg (tail_nonneg _ _ _ _ _ _)]
  simp only [tail,integral_mul_const,(cap_integral (mul_nonneg hν.le (abs_nonneg (z-d))) hr).2,
    moment, rpow_one]
  ring

theorem envelope_time_int (hν : 0 < ν) (hr : 0 < rate) (x y : X d)
    (hw : weighted (moment d 1) x y < ⊤) :
    IntegrableOn (fun t => envelope ν rate t x y) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const (hDist x y)).add
    (tail_prod_int hν hr x y hw).integral_prod_left

theorem envelope_summable (hν : 0 < ν) (hr : 0 < rate) (hL : 0 < L) (x y : X d)
    (hw : weighted (moment d 1) x y < ⊤) :
    Summable fun j : ℕ => envelope ν rate (j*L) x y := by
  have ha := envelope_antitone ν (mul_pos hr hL) x y
  have he : ∀ t : ℝ, envelope ν rate (t*L) x y = envelope ν (rate*L) t x y := by
    intro t
    simp only [envelope,tail,neg_mul,
      show rate * (t*L) = rate*L*t by ring]
  simp_rw [he]
  exact (ha.antitoneOn _).summable_of_integrableOn_Ioi_zero
    (envelope_time_int hν (mul_pos hr hL) x y hw) (fun _ _ => envelope_nonneg _ _ _ _ _)

end PeriodicFronts
