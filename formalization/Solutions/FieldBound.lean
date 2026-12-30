module
public import Solutions.Sensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite-time control of the coupled scalar field

The cubic points inward at large fields. The half-line estimate costs only
a linear function of the maximum field, even before the range of the
density has been established.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε η t T M : ℝ} {q : Ambient} {Q : ℝ → Ambient}

theorem OnSegment.field_deriv (h : OnSegment ε η q Q T) (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => (Q r).snd) (drive (Q t) / η) (Icc 0 T) t := by
  let f : ℝ → ℝ := fun r => drive (Q (projIcc 0 T hT r))
  have hf : Continuous f := continuous_drive.comp (h.1.domRestrict.comp continuous_projIcc)
  have he : EqOn f (fun r => drive (Q r)) (Icc 0 T) := by
    intro r hr
    simp only [f, projIcc_of_mem _ hr]
  have hv : EqOn (fun r => (Q r).snd) (fun r => q.snd + η⁻¹ * ∫ s in (0 : ℝ)..r, f s)
      (Icc 0 T) := by
    intro r hr
    dsimp only
    rw [h.2 hr, advance, WithLp.toLp_snd, intervalIntegral.integral_of_le hr.1,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    dsimp only
    congr 2
    exact (setIntegral_congr_fun measurableSet_Ioc
      (he.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)))).symm
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  rw [div_eq_inv_mul, ← show f t = drive (Q t) from he ht]
  exact ((hd.const_mul η⁻¹).const_add q.snd).hasDerivWithinAt.congr hv (hv ht)

theorem deriv_left_sign {f : ℝ → ℝ} {s a v : ℝ} (hs : a < s)
    (hd : HasDerivWithinAt f v (Icc a s) s)
    (hm : ∀ r ∈ Icc a s, f r ≤ f s) : 0 ≤ v := by
  have he := hd.mono_of_mem_nhdsWithin (s := Iio s)
    (mem_of_superset (Ico_mem_nhdsLT hs) Ico_subset_Icc_self)
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp he)
  filter_upwards [Ioo_mem_nhdsLT hs] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r (Ioo_subset_Icc_self hr)))
    (sub_nonpos.mpr hr.2.le)

theorem cubic_outer (h : 2 ≤ M) : R M < -(M^2) ∧ M^2 < R (-M) := by
  have h₁ : 2*M ≤ M^2 := by nlinarith
  have h₂ : 2*M^2 ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg M)]
  unfold R
  constructor <;> nlinarith

def observationBase (ε T : ℝ) (q : Ambient) :=
  4 * (‖refExcess‖ + ‖q.fst - refExcess‖ + T * ‖refSource ε‖)

def fieldCap (ε T : ℝ) (q : Ambient) :=
  2 + |q.snd| + observationBase ε T q + 7*T

theorem observationBase_nn (ε : ℝ) (hT : 0 ≤ T) (q : Ambient) :
    0 ≤ observationBase ε T q := by unfold observationBase; positivity

theorem fieldCap_pos (ε : ℝ) (hT : 0 ≤ T) (q : Ambient) :
    0 < fieldCap ε T q := by unfold fieldCap; have := observationBase_nn ε hT q; positivity

theorem OnSegment.sensor_cap (h : OnSegment ε η q Q t) (hε : 0 < ε)
    (ht : 0 ≤ t) (htT : t ≤ T) (hM : ∀ r ∈ Icc 0 t, |(Q r).snd| ≤ M)
    (hm : fieldCap ε T q ≤ M) (s : ℝ) (hs : s ∈ Icc 0 t) :
    |4 * partialMass (Iio 0) (Q s).fst| ≤ M^2 := by
  have hT := ht.trans htT
  have hb := observationBase_nn ε hT q
  unfold fieldCap at hm
  have h₂ : 2 ≤ M := by linarith [abs_nonneg q.snd]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (mul_le_mul_of_nonneg_left (h.half_le hε hs hM 0)
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  calc
    _ ≤ observationBase ε T q + 7*T*M := by
      unfold observationBase
      have hM₀ : 0 ≤ M := by linarith
      have hc := mul_le_mul_of_nonneg_right (hs.2.trans htT)
        (show 0 ≤ 7*M/4 + ‖refSource ε‖ by positivity)
      linarith
    _ ≤ (observationBase ε T q + 7*T)*M := by nlinarith
    _ ≤ M^2 := by rw [sq]; gcongr; linarith [abs_nonneg q.snd]


theorem OnSegment.field_bound (h : OnSegment ε η q Q t) (hε : 0 < ε) (hη : 0 < η)
    (ht : 0 ≤ t) (htT : t ≤ T) : ∀ r ∈ Icc 0 t, |(Q r).snd| < fieldCap ε T q := by
  let e := fun r => (Q r).snd
  have hc : ContinuousOn e (Icc 0 t) :=
    (WithLp.continuous_snd 1 L1 ℝ).comp_continuousOn h.1
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc.abs
  let M := |e s|
  have hM : ∀ r ∈ Icc 0 t, |(Q r).snd| ≤ M := fun _ hr => hm hr
  suffices hlt : M < fieldCap ε T q from fun r hr => (hM r hr).trans_lt hlt
  by_contra! hge
  have hb := observationBase_nn ε (ht.trans htT) q
  have h₂ : 2 ≤ M := by unfold fieldCap at hge; linarith [abs_nonneg q.snd, ht.trans htT]
  have hs' : 0 < s := by
    refine lt_of_le_of_ne hs.1 (fun he => ?_)
    have he' : M = |q.snd| := by unfold M e; rw [← he, h.zero ht]
    unfold fieldCap at hge
    linarith [ht.trans htT]
  have hv := abs_le.mp (h.sensor_cap hε ht htT hM hge s hs)
  have hd := (h.mono hs.2).field_deriv hs'.le (right_mem_Icc.mpr hs'.le)
  have hr := cubic_outer h₂
  rcases le_total 0 (Q s).snd with hs₀|hs₀
  · have he : M = (Q s).snd := abs_of_nonneg hs₀
    have hv' := deriv_left_sign hs' hd fun r hr =>
      ((le_abs_self _).trans (hM r (Icc_subset_Icc_right hs.2 hr))).trans he.le
    apply hv'.not_gt
    apply div_neg_of_neg_of_pos _ hη
    rw [drive, ← he]
    exact mul_neg_of_pos_of_neg (by norm_num [beta]) (sub_neg.mpr (hr.1.trans_le hv.1))
  · have he : M = -(Q s).snd := abs_of_nonpos hs₀
    have hv' := deriv_left_sign hs' hd.neg fun r hr =>
      ((neg_le_abs _).trans (hM r (Icc_subset_Icc_right hs.2 hr))).trans he.le
    apply hv'.not_gt
    apply neg_neg_of_pos
    apply div_pos _ hη
    rw [drive, show (Q s).snd = -M by linarith]
    exact mul_pos (by norm_num [beta]) (sub_pos.mpr (hv.2.trans_lt hr.2))

end PeriodicFronts
