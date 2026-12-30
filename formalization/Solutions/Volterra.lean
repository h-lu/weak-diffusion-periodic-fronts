module
public import Solutions.Duhamel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounds for Volterra operators with a square-root singularity

We use an exponential weight on each finite time interval. The choices below
work for all positive parameters, without a relation between the parameters.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {t T B D₀ : ℝ}

theorem reverse_time_int {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (ht : 0 ≤ t) (hf : IntegrableOn f (Ioo 0 t)) :
    IntegrableOn (fun r => f (t-r)) (Ioo 0 t) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at hf ⊢
  simpa using (hf.comp_sub_left t).symm

theorem reverse_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 ≤ t) (f : ℝ → E) :
    (∫ r in Ioo 0 t, f (t-r)) = ∫ r in Ioo 0 t, f r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left f, sub_self, sub_zero,
    intervalIntegral.integral_of_le ht]

theorem root_int (ht : 0 ≤ t) (C : ℝ) :
    IntegrableOn (fun s => C / √s) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, C / √s) = C * (2 * √t) := by
  obtain ⟨hi, hv⟩ := singular_scaled ht C
  exact ⟨by simpa using reverse_time_int ht hi,
    by rw [← reverse_time ht]; simpa using hv⟩

theorem exp_weight (hB : 0 ≤ B) (ht : 0 ≤ t) : exp (-(B*t)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB ht))

theorem small_weight {k : ℝ → ℝ} (hk : IntegrableOn k (Ioo 0 T))
    (hp : ∀ s : ℝ, 0 < s → 0 ≤ k s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 T,
      (∫ r in Ioo 0 t, k (t-r) * exp (-(B*(t-r)))) ≤ δ := by
  have hi : ∀ B : ℝ, 0 ≤ B →
      IntegrableOn (fun s => k s * exp (-(B*s))) (Ioo 0 T) := by
    intro B hB
    refine hk.integrable.mul_bdd (c := 1) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_weight hB hs.1.le
  have hlim : Tendsto (fun B => ∫ s in Ioo 0 T, k s * exp (-(B*s))) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioo 0 T))
        (F := fun B s => k s * exp (-(B*s))) (f := fun _ => 0) k
        ((eventually_ge_atTop (0 : ℝ)).mono fun b hb => (hi b hb).aestronglyMeasurable) (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp s hs.1) (exp_pos _).le)]
          exact mul_le_of_le_one_right (hp s hs.1) (exp_weight hb hs.1.le)) hk (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have h : Tendsto (fun b : ℝ => -(b*s)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hs.1)
          simpa using (tendsto_exp_atBot.comp h).const_mul (k s)))
  obtain ⟨B, hB, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨B, hB, fun t ht => ?_⟩
  rw [reverse_time ht.1 (fun s => k s * exp (-(B*s)))]
  refine le_trans (setIntegral_mono_set (hi B hB.le) ?_ ?_) (le_of_lt hb)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (hp s hs.1) (exp_pos _).le
  · exact Eventually.of_forall fun _ h => ⟨h.1, h.2.trans_le ht.2⟩

/-- Pointwise majorization by a history times an exponential yields the same
exponential at the terminal time, multiplied by the weighted kernel mass. -/
theorem volterra_bound {k f : ℝ → ℝ} (hB : 0 ≤ B)
    (hk : IntegrableOn (fun r => k (t-r)) (Ioo 0 t))
    (hf : IntegrableOn f (Ioo 0 t))
    (hle : ∀ r ∈ Ioo 0 t, f r ≤ k (t-r) * (D₀ * exp (B*r))) :
    (∫ r in Ioo 0 t, f r) ≤ (∫ r in Ioo 0 t, k (t-r) * exp (-(B*(t-r)))) *
      (D₀ * exp (B*t)) := by
  have hi : IntegrableOn (fun r => k (t-r) * exp (-(B*(t-r)))) (Ioo 0 t) := by
    refine hk.integrable.mul_bdd (c := 1) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_weight hB (sub_nonneg.mpr hr.2.le)
  rw [← integral_mul_const]
  refine integral_mono_ae hf (hi.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  refine (hle r hr).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← exp_add, show -(B*(t-r))+B*t = B*r by ring, mul_assoc]


theorem exp_control {f : ℝ → ℝ} {C : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h : ∀ A : ℝ, 0 ≤ A → (∀ r ∈ Icc 0 T, f r ≤ A * exp (B*r)) →
      ∀ t ∈ Icc 0 T, f t ≤ C + 1/2 * (A * exp (B*t))) :
    ∀ t ∈ Icc 0 T, f t ≤ 2 * C * exp (B*t) := by
  have hc : ContinuousOn (fun t => f t / exp (B*t)) (Icc 0 T) :=
    hf.div (by fun_prop) (fun t _ => (exp_pos _).ne')
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
  let A := f u / exp (B*u)
  have ha : 0 ≤ A := div_nonneg (hp u hu) (exp_pos _).le
  have he : ∀ r ∈ Icc 0 T, f r ≤ A * exp (B*r) :=
    fun r hr => (div_le_iff₀ (exp_pos _)).mp (hm hr)
  have hb := h A ha he u hu
  have hx : A * exp (B*u) = f u := div_mul_cancel₀ _ (exp_pos _).ne'
  have hu' := one_le_exp_iff.mpr (mul_nonneg hB hu.1)
  have hA : A ≤ 2 * C := by nlinarith [le_mul_of_one_le_right ha hu']
  exact fun t ht => (he t ht).trans (mul_le_mul_of_nonneg_right hA (exp_pos _).le)

end PeriodicFronts
