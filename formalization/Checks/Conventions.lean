module
public import Checks.Witnesses
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficients, mass slices and phase distances

Consistency tests on the definitions. No time evolution is constructed here.
-/

public section
namespace PeriodicFronts
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
variable {d : ℝ}

/-- Right sides after the change of field and observation described after (1.2). -/
theorem shifted_laws (E_b M : ℝ) :
    F (E_b - 39 / 25) = -(7 * (39 / 25 - E_b)) ∧
    beta * (R (E_b - 39 / 25) - (-4 * M)) =
      29 / 50 + 3 / 5 * (E_b - 3 / 2) - 2 * (E_b - 3 / 2) ^ 3 + 4 / 5 * M := by
  unfold F R beta
  constructor <;> ring

/-- The Duhamel term uses the derivative in x of the Gaussian at x − y. -/
theorem gaussian_slope (ε a z : ℝ) :
    HasDerivAt (kernel ε a) (kernelX ε a z) z := by
  have hp := (((hasDerivAt_id' z).fun_pow 2).fun_neg.div_const (4 * ε * a)).exp
  apply (hp.div_const (Real.sqrt (4 * Real.pi * ε * a))).congr_deriv
  unfold kernelX kernel
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv, mul_inv_rev]
  ring

theorem fold_values :
    sLow = 29 / 10 - 2 / Real.sqrt 10 ∧ sHigh = 29 / 10 + 2 / Real.sqrt 10 ∧
    sZero = 38473 / 12500 := by
  have hp : 0 < Real.sqrt 10 := by positivity
  have hs : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  unfold sLow sHigh sZero eL eR R
  refine ⟨?_, ?_, by norm_num⟩ <;> field_simp <;> ring_nf <;> rw [hs] <;> ring

theorem threshold_order : 0 < sLow ∧ sLow < sZero ∧ sZero < sHigh := by
  have h₁ : 3 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨hl, hh, hz⟩ := fold_values
  rw [hl, hh, hz]
  have hp : 0 < Real.sqrt 10 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

theorem threshold_cases :
    floorS (-sLow / 4) = sLow ∧ floorS (-sZero / 4) = sZero ∧
    ∀ d : ℝ, 0 ≤ d → floorS d = 0 := by
  obtain ⟨hl, hz, _⟩ := threshold_order
  refine ⟨?_, ?_, ?_⟩
  · rw [floorS, max_eq_left (by linarith)]
    ring
  · rw [floorS, max_eq_left (by linarith)]
    ring
  · intro d hd
    rw [floorS, max_eq_right (by linarith), mul_zero]

/-- The identity in (1.4) holds for all physical data. -/
theorem observation_split (q : D d) :
    -d = observe q / 4 - ∫ z in Ioi (0 : ℝ), 1 - density q z := by
  have ht := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (excess_integrable q)
  rw [compl_Iic, signed_mass, integral_Iic_eq_integral_Iio] at ht
  have hl : (∫ z in Iio (0 : ℝ), density q z - step z) = (∫ z in Iio (0 : ℝ), density q z) := by
    refine setIntegral_congr_fun measurableSet_Iio fun z hz => ?_
    simp [step, not_lt.mpr (le_of_lt (show z < 0 from hz))]
  have hr : (∫ z in Ioi (0 : ℝ), density q z - step z) =
      -(∫ z in Ioi (0 : ℝ), 1 - density q z) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp [step, show 0 < z from hz]
  rw [hl, hr] at ht
  unfold observe
  linarith

theorem observation_floor (q : D d) : floorS d ≤ observe q := by
  have hl : 0 ≤ ∫ z in Iio (0 : ℝ), density q z :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae ((data_range q).mono fun _ h => h.1))
  have hr : 0 ≤ ∫ z in Ioi (0 : ℝ), 1 - density q z :=
    setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae ((data_range q).mono fun _ h => sub_nonneg.mpr h.2))
  rw [floorS, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  refine max_le (by linarith [observation_split q]) ?_
  unfold observe
  linarith

/-- Admissible perturbations have zero integral in the density component. -/
theorem zero_integral (x y : X d) : (∫ z, deltaN x y z) = 0 := by
  simp_rw [deltaN, difference_eq, ← excess_eq]
  rw [integral_sub (excess_integrable _) (excess_integrable _), signed_mass, signed_mass, sub_self]

theorem hDist_separates (x y : X d) : hDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨hj, he⟩ := (add_eq_zero_iff_of_nonneg dist_nonneg (abs_nonneg _)).mp h
    have hjet := dist_eq_zero.mp hj
    have hx : SobolevGraph (base x) (jet x) := x.property
    have hy : SobolevGraph (base y) (jet y) := y.property
    rw [hjet] at hx
    apply base_injective
    apply data_ext _ (sub_eq_zero.mp (abs_eq_zero.mp he))
    filter_upwards [hx.1.symm.trans hy.1] with z hz using sub_left_inj.mp hz
  · rintro rfl
    simp [hDist]

theorem inf_zero (x : X d) (Φ : ℝ → X d) :
    IsGLB (range fun θ => dist x (Φ θ)) (distZero x Φ) := by
  refine isGLB_ciInf ⟨0, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact dist_nonneg

theorem inf_h (x : X d) (Φ : ℝ → X d) :
    IsGLB (range fun θ => hDist x (Φ θ)) (distH x Φ) := by
  refine isGLB_ciInf ⟨0, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact hDist_nonneg _ _

private theorem attained {ε η : ℝ} {Φ : ℝ → X d} (hp : RegularPeriodic ε η Φ)
    {g : X d → ℝ} (hc : Continuous g) {r : ℝ} (hr : IsGLB (range fun θ => g (Φ θ)) r) :
    ∃ θ, g (Φ θ) = r := by
  obtain ⟨h, T, hT, hP⟩ := hp
  have hf := hc.comp (continuousOn_univ.mp h.1)
  have hk : IsCompact (range (g ∘ Φ)) := by
    rw [← (hP.comp g).image_Icc hT 0]
    exact isCompact_Icc.image hf
  obtain ⟨a, ha⟩ := hk.exists_isLeast (range_nonempty _)
  exact (ha.isGLB.unique hr) ▸ ha.1

/-- Independent minimizing phases exist for both distances. -/
theorem phases_attained {ε η : ℝ} {Φ : ℝ → X d} (hp : RegularPeriodic ε η Φ) (x : X d) :
    (∃ θ, dist x (Φ θ) = distZero x Φ) ∧ (∃ θ, hDist x (Φ θ) = distH x Φ) := by
  have hj : Continuous (jet (d := d)) :=
    (WithLp.continuous_snd 1 (D d) Jet).comp continuous_subtype_val
  have hb : Continuous (base (d := d)) :=
    (WithLp.continuous_fst 1 (D d) Jet).comp continuous_subtype_val
  have he : Continuous (field (d := d)) :=
    (WithLp.continuous_snd 1 PeriodicFronts.L1 ℝ).comp continuous_subtype_val
  exact ⟨attained (g := dist x) hp (continuous_const.dist continuous_id) (inf_zero x Φ),
    attained (g := hDist x) hp ((continuous_const.dist hj).add
      (continuous_const.sub (he.comp hb)).abs) (inf_h x Φ)⟩

theorem envelope_initial {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) (x y : X d) :
    envelope ν rate 0 x y = dist x y := by
  have he : ∀ z : ℝ, 1 ≤ Real.exp (ν * |z - d|) :=
    fun z => Real.one_le_exp_iff.mpr (mul_nonneg hν (abs_nonneg _))
  simp [envelope, tail, dist_as_sum, min_eq_left (he _)]

/-- A finite weighted perturbation really has a finite Lebesgue integral, and
conversely. This applies to both of the positive weight families in (1.6)–(1.7). -/
theorem weighted_finite {W : ℝ → ℝ} (hm : Measurable W) (hp : ∀ z, 0 ≤ W z)
    (x y : X d) : weighted W x y < ⊤ ↔ Integrable (fun z => W z * |deltaN x y z|) := by
  have h : 0 ≤ᵐ[volume] (fun z => W z * |deltaN x y z|) :=
    Eventually.of_forall fun z => mul_nonneg (hp z) (abs_nonneg _)
  have ha : AEStronglyMeasurable (fun z => W z * |deltaN x y z|) volume :=
    (hm.mul (continuous_abs.measurable.comp ((density_measurable (base x)).sub
      (density_measurable (base y))))).aestronglyMeasurable
  rw [weighted, ENNReal.add_lt_top, ← hasFiniteIntegral_iff_ofReal h]
  exact ⟨fun h' => ⟨ha, h'.2⟩, fun h' => ⟨ENNReal.ofReal_lt_top, h'.2⟩⟩

theorem weighted_value {W : ℝ → ℝ} (hm : Measurable W) (hp : ∀ z, 0 ≤ W z)
    (x y : X d) (h : weighted W x y < ⊤) :
    (weighted W x y).toReal = hDist x y + ∫ z, W z * |deltaN x y z| := by
  have hi := (weighted_finite hm hp x y).mp h
  have hn : 0 ≤ᵐ[volume] (fun z => W z * |deltaN x y z|) :=
    Eventually.of_forall fun z => mul_nonneg (hp z) (abs_nonneg _)
  rw [weighted, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (hasFiniteIntegral_iff_ofReal hn |>.mp hi.2).ne,
    ENNReal.toReal_ofReal (hDist_nonneg _ _), integral_eq_lintegral_of_nonneg_ae hn hi.1]

private theorem on_interval {P : ℝ → Prop} (h : ∀ᵐ z : ℝ, P z) {a b : ℝ} (h₀ : a < b) :
    ∃ z ∈ Ioo a b, P z := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae _ (ae_restrict_of_ae h)
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h₀)).ne'

/-- At every mass and field a *single* datum has no monotone representative and
no representative symmetric about d. An interval left of d is filled, and the
central interval is empty. -/
theorem irregular_data (d E : ℝ) :
    ∃ q : D d, field q = E ∧ ∀ n : ℝ → ℝ, n =ᵐ[volume] density q →
      ¬ Monotone n ∧ ¬ (∀ z : ℝ, n (d - z) = 1 - n (d + z)) := by
  let f := fun z => step (z - (d - 2)) - step (z - (d - 1)) + step (z - (d + 1))
  have hb : ∀ᵐ z : ℝ, f z ∈ Icc (0 : ℝ) 1 := by
    refine Eventually.of_forall fun z => ?_
    simp only [f, step, mem_Icc]
    split_ifs <;> constructor <;> linarith
  have h : (fun z => f z - step z) =
      ((fun z => step (z - (d - 2)) - step z) - (fun z => step (z - (d - 1)) - step z)) +
       (fun z => step (z - (d + 1)) - step z) := by
    funext z
    simp only [f, Pi.add_apply, Pi.sub_apply]
    ring
  have hi := (step_integrable (d - 2)).sub (step_integrable (d - 1))
  have hm : (∫ z, f z - step z) = -d := by
    rw [h, integral_add' hi (step_integrable _), integral_sub' (step_integrable _)
      (step_integrable _), step_mass, step_mass, step_mass]
    ring
  have ht : Integrable (fun z => f z - step z) := by
    rw [h]
    exact hi.add (step_integrable _)
  obtain ⟨q, hq, he⟩ := (data_iff (d := d) f E).mpr ⟨hb, ht, hm⟩
  have empty : ∀ z ∈ Ioo (d - 1) (d + 1), f z = 0 := by
    rintro z ⟨hl, hu⟩
    simp only [f, step]
    split_ifs <;> linarith
  refine ⟨q, he, ?_⟩
  intro n hn
  have ha := hn.trans hq
  constructor
  · intro hmono
    obtain ⟨x, ⟨hx, hx'⟩, h₁⟩ := on_interval ha (show d - 2 < d - 1 by linarith)
    obtain ⟨y, hy, h₂⟩ := on_interval ha (show d - 1 < d + 1 by linarith)
    have hxy := hmono (hx'.trans hy.1).le
    rw [h₁, h₂, empty y hy] at hxy
    simp only [f, step] at hxy
    split_ifs at hxy <;> linarith
  · intro hs
    have hl := ((Measure.measurePreserving_neg volume).add_left volume d).quasiMeasurePreserving.ae_eq_comp ha
    have hr := (measurePreserving_add_left volume d).quasiMeasurePreserving.ae_eq_comp ha
    obtain ⟨z, ⟨hz, hz'⟩, h₁, h₂⟩ := on_interval (hl.and hr) (show (0 : ℝ) < 1 by norm_num)
    change n (d + -z) = f (d + -z) at h₁
    change n (d + z) = f (d + z) at h₂
    rw [empty _ ⟨by linarith, by linarith⟩, ← sub_eq_add_neg] at h₁
    rw [empty _ ⟨by linarith, by linarith⟩] at h₂
    linarith [hs z]

end PeriodicFronts
