module
public import Solutions.HeatClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The heat integral on the excess coordinate

We subtract the specified reference inside the initial heat evolution and
retain its second derivative in the Duhamel integrand. All integrals on
the space of equivalence classes are in physical time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter Real
open scoped Topology
set_option autoImplicit false
variable {d ε t a : ℝ}

theorem refD_int : Integrable refD := by
  have h := current_integrable (ref_excess_integrable.toL1 _)
  refine (h.const_mul 2).congr ?_
  filter_upwards [ref_excess_integrable.coeFn_toL1] with z hz
  rw [hz, add_sub_cancel, mobility_eq (show ref z ∈ Icc (0 : ℝ) 1 from
    ⟨(ref_bounds z).1.le, (ref_bounds z).2.le⟩)]
  unfold refD
  ring

theorem refDD_int : Integrable refDD := by
  refine (refD_int.abs.const_mul 2).mono' refDD_cont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  obtain ⟨hp, hm⟩ := ref_bounds z
  rw [Real.norm_eq_abs, refDD, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem refDD_mass : (∫ z, refDD z) = 0 := by
  have h : (fun z => refDD (-z)) = fun z => -refDD z := by
    funext z
    unfold refDD refD
    rw [ref_sym]
    ring
  have hv := integral_neg_eq_self refDD volume
  rw [h, integral_neg] at hv
  linarith

def refExcess : L1 := ref_excess_integrable.toL1 _

def refSource (ε : ℝ) : L1 := ε • refDD_int.toL1 _

theorem refExcess_ae :
    (refExcess : ℝ → ℝ) =ᵐ[volume] fun x => ref x - step x :=
  ref_excess_integrable.coeFn_toL1

theorem refSource_ae (ε : ℝ) :
    (refSource ε : ℝ → ℝ) =ᵐ[volume] fun x => ε * deriv (deriv ref) x := by
  rw [ref_second]
  filter_upwards [Lp.coeFn_smul ε (refDD_int.toL1 _), refDD_int.coeFn_toL1] with z hz he
  simp only [refSource, hz, Pi.smul_apply, smul_eq_mul, he]

theorem refSource_mass (ε : ℝ) : (∫ z, refSource ε z) = 0 := by
  rw [integral_congr_ae (refSource_ae ε), ref_second, integral_const_mul, refDD_mass, mul_zero]

/-- The initial density contributes its difference from N. -/
theorem ref_sub_ae (q : D d) :
    ((q.val.fst - refExcess : L1) : ℝ → ℝ) =ᵐ[volume] fun x => density q x - ref x := by
  filter_upwards [Lp.coeFn_sub q.val.fst refExcess, refExcess_ae] with x hx he
  rw [hx, Pi.sub_apply, he, density]
  ring

/-- Duhamel source in L¹, also meaningful for the extended flux on the ambient space. -/
def heatForcing (ε a : ℝ) (q : Ambient) : L1 :=
  convL (heatXL ε a) (advect q) + convL (heatL ε a) (refSource ε)

/-- Its continuous version at positive lag. -/
def heatDensity (ε a : ℝ) (q : Ambient) (x : ℝ) : ℝ :=
  sweep (kernelX ε a) (advect q) x + sweep (kernel ε a) (refSource ε) x

theorem heatForcing_ae (hε : 0 < ε) (ha : 0 < a) (q : Ambient) :
    (heatForcing ε a q : ℝ → ℝ) =ᵐ[volume] heatDensity ε a q :=
  (Lp.coeFn_add _ _).trans
    ((convL_version (heatXL_ae hε ha) (EventuallyEq.refl _ _)).add
      (convL_version (heatL_ae hε ha) (EventuallyEq.refl _ _)))

theorem heatForcing_tendsto {α : Type*} {l : Filter α} {A : α → ℝ} {q : Ambient} {Q : α → Ambient}
    (hε : 0 < ε) (ha : 0 < a) (hA : Tendsto A l (𝓝 a)) (hQ : Tendsto Q l (𝓝 q)) :
    Tendsto (fun i => heatForcing ε (A i) (Q i)) l (𝓝 (heatForcing ε a q)) :=
  (convL_tendsto ((heatXL_cont hε ha).tendsto.comp hA) ((continuous_advect.tendsto q).comp hQ)).add
    (convL_tendsto ((heatL_cont hε ha).tendsto.comp hA) tendsto_const_nhds)

theorem heatDensity_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A z : α → ℝ} {q : Ambient} {Q : α → Ambient} {x : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hA : Tendsto A l (𝓝 a)) (hQ : Tendsto Q l (𝓝 q))
    (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => heatDensity ε (A i) (Q i) (z i)) l (𝓝 (heatDensity ε a q x)) :=
  (heatX_sweep_limit hε ha hA ((continuous_advect.tendsto q).comp hQ) hz).add
    (heat_sweep_limit hε ha hA tendsto_const_nhds hz)

theorem heatForcing_mass (hε : 0 < ε) (ha : 0 < a) (q : Ambient) :
    (∫ x, heatForcing ε a q x) = 0 := by
  unfold heatForcing
  rw [integral_congr_ae (Lp.coeFn_add _ _), integral_add' (l1_integrable _) (l1_integrable _),
    convL_mass, convL_mass, integral_congr_ae (heatXL_ae hε ha), heatX_mass hε ha,
    refSource_mass, zero_mul, mul_zero, add_zero]

theorem heatForcing_norm (hε : 0 < ε) (ha : 0 < a) (q : Ambient) :
    ‖heatForcing ε a q‖ ≤ heatCost ε / √a * ‖advect q‖ + ‖refSource ε‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← heatXL_norm hε ha]
    exact convL_norm _ _
  · simpa only [heatL_norm hε ha, one_mul] using convL_norm (heatL ε a) (refSource ε)

theorem heatForcing_dist (hε : 0 < ε) (ha : 0 < a) (q r : Ambient) :
    dist (heatForcing ε a q) (heatForcing ε a r) ≤
      heatCost ε / √a * dist (advect q) (advect r) := by
  rw [heatForcing, heatForcing, dist_add_right, ← heatXL_norm hε ha]
  exact convL_dist _ _ _

theorem heatForcing_integrable {Q : ℝ → Ambient} (hε : 0 < ε) (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) :
    IntegrableOn (fun r => heatForcing ε (t-r) (Q r)) (Ioo 0 t) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_advect.comp_continuousOn hQ)
  have hc : ContinuousOn (fun r => heatForcing ε (t-r) (Q r)) (Ioo 0 t) := by
    intro r hr
    exact heatForcing_tendsto hε (sub_pos.mpr hr.2) (continuousWithinAt_id.tendsto.const_sub t) ((hQ.mono Ioo_subset_Icc_self) r hr)
  have hi := ((singular_scaled ht (heatCost ε)).1.mul_const C).add
    (integrableOn_const (C := ‖refSource ε‖) measure_Ioo_lt_top.ne)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  refine (heatForcing_norm hε (sub_pos.mpr hr.2) _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (hC r (Ioo_subset_Icc_self hr)) (div_nonneg (heatCost_pos hε).le (sqrt_nonneg _))) le_rfl

theorem heatDensity_measurable {Q : ℝ → Ambient} (hε : 0 < ε)
    (hQ : ContinuousOn Q (Icc 0 t)) :
    AEStronglyMeasurable (Function.uncurry fun r x => heatDensity ε (t-r) (Q r) x)
      ((volume.restrict (Ioo 0 t)).prod volume) := by
  have hc : ContinuousOn (Function.uncurry fun r x => heatDensity ε (t-r) (Q r) x)
      (Ioo 0 t ×ˢ (univ : Set ℝ)) := by
    intro p hp
    have hv := hQ.comp (continuous_fst.continuousOn (s := Ioo 0 t ×ˢ (univ : Set ℝ)))
      (fun _ h => Ioo_subset_Icc_self h.1)
    exact heatDensity_tendsto hε (sub_pos.mpr hp.1.2)
      (continuous_fst.continuousWithinAt.tendsto.const_sub t) (hv p hp)
      continuous_snd.continuousWithinAt
  have hm := hc.aestronglyMeasurable (μ := volume.prod volume)
    (measurableSet_Ioo.prod MeasurableSet.univ)
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm

/-- Fubini for the actual spatial convolution after integrating out the earlier space point. -/
theorem heatForcing_versions {Q : ℝ → Ambient} (hε : 0 < ε) (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) :
    ∀ᵐ x : ℝ, IntegrableOn (fun r => heatDensity ε (t-r) (Q r) x) (Ioo 0 t) ∧
      (∫ r in Ioo 0 t, heatForcing ε (t-r) (Q r)) x =
        ∫ r in Ioo 0 t, heatDensity ε (t-r) (Q r) x := by
  have hv := l1_integral_versions (heatForcing_integrable hε ht hQ)
    (heatDensity_measurable hε hQ) ((ae_restrict_mem measurableSet_Ioo).mono
      fun r hr => heatForcing_ae hε (sub_pos.mpr hr.2) (Q r))
  exact hv.1.prod_left_ae.and hv.2

end PeriodicFronts
