module
public import Solutions.Picard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integrating the equation over a half-line

The divergence kernel becomes a nonnegative, normalized Gaussian at the
boundary. Consequently the change of the half-line mass admits a bound
independent of the total L¹ size of the earlier density.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε η t T d M : ℝ} {q : Ambient} {Q : ℝ → Ambient}

theorem shifted_half (f : ℝ → ℝ) (b y : ℝ) :
    (∫ x in Iio b, f (x-y)) = ∫ z in Iio (b-y), f z := by
  have he : (fun x => x-y) ⁻¹' Iio (b-y) = Iio b := by
    ext x
    simp only [mem_preimage, mem_Iio, sub_lt_sub_iff_right]
  rw [← he]
  exact (measurePreserving_sub_right volume y).setIntegral_preimage_emb
    (Homeomorph.subRight y).measurableEmbedding _ _

theorem half_advect (hε : 0 < ε) (ht : 0 < t) (b : ℝ) (u : L1) :
    partialMass (Iio b) (convL (heatXL ε t) u) = sweep (kernel ε t) u b := by
  rw [partialMass_apply, integral_congr_ae (ae_restrict_of_ae
    (convL_version (heatXL_ae hε ht) (EventuallyEq.refl _ (u : ℝ → ℝ))))]
  unfold sweep
  have hi := (sweep_product (heatX_int hε ht) (l1_integrable u)).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := Iio b)) le_rfl)
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_mul_const, shifted_half, Measure.restrict_congr_set Iio_ae_eq_Iic,
    heatX_half hε ht]

theorem half_forcing_le (hε : 0 < ε) (ht : 0 < t) (b : ℝ) (q : Ambient) :
    |partialMass (Iio b) (heatForcing ε t q)| ≤ 7 * |q.snd| / 4 + ‖refSource ε‖ := by
  rw [heatForcing, map_add, half_advect hε ht]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hh := sweep_pointwise (heat_int hε ht)
      (l1_integrable (advect q)).aestronglyMeasurable (advect_bound q) b
    rwa [heat_norm hε ht, one_mul, F, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at hh
  · refine (l1_restrict_bound _ _).trans ((convL_norm _ _).trans ?_)
    rw [heatL_norm hε ht, one_mul]

theorem half_source_le (hε : 0 < ε) (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) (hM : ∀ r ∈ Icc 0 t, |(Q r).snd| ≤ M) (b : ℝ) :
    |partialMass (Iio b) (sourceL ε t Q)| ≤ t * (7*M/4 + ‖refSource ε‖) := by
  have hi := heatForcing_integrable hε ht hQ
  rw [sourceL, ← (partialMass _).integral_comp_comm hi]
  refine abs_integral_le_integral_abs.trans ?_
  have he : (∫ _ : ℝ in Ioo 0 t, 7*M/4 + ‖refSource ε‖) = t * (7*M/4 + ‖refSource ε‖) := by
    rw [setIntegral_const, volume_real_Ioo, sub_zero, max_eq_left ht, smul_eq_mul]
  refine (integral_mono_ae (((partialMass _).integrable_comp hi).abs)
    (integrableOn_const measure_Ioo_lt_top.ne) ?_).trans he.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (half_forcing_le hε (sub_pos.mpr hr.2) b _).trans (by
    have := hM r (Ioo_subset_Icc_self hr); gcongr)

theorem freeL_norm (hε : 0 < ε) (ht : 0 ≤ t) (q : Ambient) :
    ‖freeL ε t q‖ ≤ ‖q.fst - refExcess‖ := by
  rcases ht.eq_or_lt with h|h
  · simp [← h, freeL]
  rw [freeL, ite_eq_right h.ne', initialL]
  exact (convL_norm _ _).trans (by rw [heatL_norm hε h, one_mul])

theorem OnSegment.half_le (h : OnSegment ε η q Q T) (hε : 0 < ε)
    (ht : t ∈ Icc 0 T) (hM : ∀ r ∈ Icc 0 T, |(Q r).snd| ≤ M) (b : ℝ) :
    |partialMass (Iio b) (Q t).fst| ≤
      ‖refExcess‖ + (‖q.fst - refExcess‖ + t * (7*M/4 + ‖refSource ε‖)) := by
  rw [h.2 ht, advance, WithLp.toLp_fst, map_add, map_add]
  exact (abs_add_le _ _).trans (add_le_add (l1_restrict_bound _ _)
    ((abs_add_le _ _).trans (add_le_add ((l1_restrict_bound _ _).trans (freeL_norm hε ht.1 q))
      (half_source_le hε ht.1 (h.mono ht.2).1 (fun r hr => hM r (Icc_subset_Icc_right ht.2 hr)) b))))


theorem half_mass_lip {u : L1} (hu : ∀ᵐ x : ℝ, |u x| ≤ 1) (b c : ℝ) :
    |partialMass (Iio b) u - partialMass (Iio c) u| ≤ |b-c| := by
  wlog h : c ≤ b generalizing b c
  · rw [abs_sub_comm, abs_sub_comm b]
    exact this c b (le_of_not_ge h)
  rw [partialMass_apply, partialMass_apply, ← setIntegral_sdiff measurableSet_Iio
    (l1_integrable u).integrableOn (Iio_subset_Iio h), Iio_sdiff_Iio, ← Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h)]
  have hv : ∀ᵐ x : ℝ, ‖u x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hu
  refine (norm_setIntegral_le_of_norm_le_const_ae measure_Ico_lt_top
    (ae_restrict_of_ae hv)).trans ?_
  rw [one_mul, volume_real_Ico, max_eq_left (sub_nonneg.mpr h)]

theorem half_mass_diffusion (hε : 0 < ε) (ht : 0 < t) {u : L1}
    (hu : ∀ᵐ x : ℝ, |u x| ≤ 1) (b : ℝ) :
    |partialMass (Iio b) (convL (heatL ε t) u) - partialMass (Iio b) u| ≤
      2 * ε * heatCost ε * √t := by
  let L := partialMass (Iio b)
  have hk := heat_int hε ht
  have hi := smear_int (by simp) hk u
  have hc : Integrable (fun z => |z| * kernel ε t z) := by
    simpa only [abs_mul, abs_of_pos (heat_pos hε ht _)] using (heat_moment_int hε ht).abs
  have h₀ : (∫ z, kernel ε t z * L u) = L u := by
    rw [integral_mul_const, heat_mass hε ht, one_mul]
  rw [← smear_eq_convL (heatL_ae hε ht) u, smear, ← L.integral_comp_comm hi,
    ← h₀, ← integral_sub (L.integrable_comp hi) (hk.mul_const _),
    ← heat_first_moment hε ht]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((L.integrable_comp hi).sub (hk.mul_const _)).abs hc ?_)
  intro z
  change |L (kernel ε t z • shiftLp u z) - kernel ε t z * L u| ≤ _
  have hz : L (shiftLp u z) = partialMass (Iio (b-z)) u := by
    unfold L
    rw [partialMass_apply, integral_congr_ae (ae_restrict_of_ae (shiftLp_ae u z)), shifted_half]
    rfl
  rw [map_smul, smul_eq_mul, hz, ← mul_sub, abs_mul, abs_of_pos (heat_pos hε ht _), mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [L] using half_mass_lip hu (b-z) b)
    (heat_pos hε ht _).le

/-- A finite-time estimate uniform over initial physical densities. In particular
it does not require a uniform moment or a bound on the initial mass observation. -/
theorem OnSegment.half_change {q : D d} (h : OnSegment ε η q.val Q T)
    (hε : 0 < ε) (ht : t ∈ Icc 0 T) (hM : ∀ r ∈ Icc 0 T, |(Q r).snd| ≤ M) (b : ℝ) :
    |partialMass (Iio b) (Q t).fst - partialMass (Iio b) q.val.fst| ≤
      2*ε*heatCost ε*√t + t * (7*M/4 + ‖refSource ε‖) := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · simp [← h₀, h.zero (ht.1.trans ht.2)]
  have hu : ∀ᵐ x : ℝ, |(q.val.fst - refExcess : L1) x| ≤ 1 := by
    filter_upwards [ref_sub_ae q, data_range q] with x he hx
    rw [he, abs_le]
    constructor <;> linarith [(ref_bounds x).1, (ref_bounds x).2, hx.1, hx.2]
  have hi := half_mass_diffusion hε h₀ hu b
  rw [map_sub] at hi
  have hj := half_source_le hε ht.1 (h.mono ht.2).1
    (fun r hr => hM r (Icc_subset_Icc_right ht.2 hr)) b
  rw [h.2 ht, advance, WithLp.toLp_fst, freeL, ite_eq_right h₀.ne', initialL, map_add, map_add,
    show ∀ a b c d : ℝ, a+(b+c)-d = b-(d-a)+c by intros; ring]
  exact (abs_add_le _ _).trans (add_le_add hi hj)

end PeriodicFronts
