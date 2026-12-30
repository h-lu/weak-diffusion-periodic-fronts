module
public import Solutions.HeatSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two formulations of the heat equation in §2.1

The ambient formula entails conservation even before restricting to a mass
slice. For physical paths, it is equivalent to the frozen pointwise-in-space
integral identity with all of its integrability conditions.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t a : ℝ}

/-- Initial heat action on the coordinate n−H₀. -/
def initialL (ε t : ℝ) (q : Ambient) := convL (heatL ε t) (q.fst - refExcess)

/-- Source integral from time zero. -/
def sourceL (ε t : ℝ) (Q : ℝ → Ambient) : L1 :=
  ∫ r in Ioo 0 t, heatForcing ε (t-r) (Q r)

/-- Both integrated equations in the ambient coordinates at a strictly positive time. -/
def integralLaw (ε η : ℝ) (q : Ambient) (Q : ℝ → Ambient) (t : ℝ) : Prop :=
  (Q t).fst - refExcess = initialL ε t q + sourceL ε t Q ∧
    η*((Q t).snd - q.snd) = ∫ r in Ioo 0 t, drive (Q r)

/-- Apply the class formula to a physical path without assigning pointwise time
regularity to its chosen representatives. -/
def ambientPath (Y : ℝ → D d) (t : ℝ) : Ambient := (Y t).val

theorem ambientPath_cont {s : Set ℝ} {Y : ℝ → D d} (hY : ContinuousOn Y s) :
    ContinuousOn (ambientPath Y) s :=
  continuous_subtype_val.comp_continuousOn hY

theorem initialL_mass (hε : 0 < ε) (ht : 0 < t) (q : Ambient) :
    (∫ x, initialL ε t q x) = ∫ x, q.fst x := by
  rw [initialL, convL_mass, integral_congr_ae (heatL_ae hε ht), heat_mass hε ht, one_mul,
    integral_congr_ae (Lp.coeFn_sub _ _), integral_sub' (l1_integrable _) (l1_integrable _),
    integral_congr_ae refExcess_ae, ref_mass, sub_zero]

theorem sourceL_mass (hε : 0 < ε) (ht : 0 ≤ t) {Q : ℝ → Ambient}
    (hQ : ContinuousOn Q (Icc 0 t)) : (∫ x, sourceL ε t Q x) = 0 := by
  have hm : ∀ v : L1, (∫ x, v x) = partialMass univ v := fun v => by
    rw [partialMass_apply, Measure.restrict_univ]
  rw [hm, sourceL, ← (partialMass univ).integral_comp_comm (heatForcing_integrable hε ht hQ)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [← hm]
  exact heatForcing_mass hε (sub_pos.mpr hr.2) (Q r)

/-- Conservation follows by integrating the heat equation itself. This proof
does not use a mass-slice constraint, positivity, or the feedback identity. -/
theorem heat_conservation (hε : 0 < ε) (ht : 0 < t) {q : Ambient} {Q : ℝ → Ambient}
    (hQ : ContinuousOn Q (Icc 0 t))
    (h : (Q t).fst - refExcess = initialL ε t q + sourceL ε t Q) :
    (∫ x, (Q t).fst x) = ∫ x, q.fst x := by
  have he := congrArg (partialMass univ) h
  rw [map_sub, map_add] at he
  simp only [partialMass_apply, Measure.restrict_univ, initialL_mass hε ht,
    sourceL_mass hε ht.le hQ, integral_congr_ae refExcess_ae, ref_mass, sub_zero, add_zero] at he
  exact he

theorem initialTerm_int (hε : 0 < ε) (ht : 0 < t) (q : D d) (x : ℝ) :
    Integrable (initialTerm ε t x q) :=
  sweep_integrand (heat_cont _ _).aestronglyMeasurable (heat_upper hε ht)
    ((l1_integrable _).congr (ref_sub_ae q)) x

theorem initialL_ae (hε : 0 < ε) (ht : 0 < t) (q : D d) :
    (initialL ε t q.val : ℝ → ℝ) =ᵐ[volume] fun x => ∫ y, initialTerm ε t x q y :=
  convL_version (heatL_ae hε ht) (ref_sub_ae q)

theorem sourceTerm_int (hε : 0 < ε) (ha : 0 < a) (q : D d) (x : ℝ) :
    Integrable (sourceTerm ε a x q) :=
  (sweep_integrand (heatX_cont _ _).aestronglyMeasurable (heatX_upper hε ha)
    ((l1_integrable _).congr (advect_physical q)) x).add
    (sweep_integrand (heat_cont _ _).aestronglyMeasurable (heat_upper hε ha)
      ((l1_integrable _).congr (refSource_ae ε)) x)

theorem sourceTerm_integral (hε : 0 < ε) (ha : 0 < a) (q : D d) (x : ℝ) :
    (∫ y, sourceTerm ε a x q y) = heatDensity ε a q.val x := by
  have hf := sweep_integrand (heatX_cont _ _).aestronglyMeasurable (heatX_upper hε ha)
    ((l1_integrable _).congr (advect_physical q)) x
  have hg := sweep_integrand (heat_cont _ _).aestronglyMeasurable (heat_upper hε ha)
    ((l1_integrable _).congr (refSource_ae ε)) x
  unfold sourceTerm heatDensity
  rw [integral_add hf hg, sweep_congr (EventuallyEq.refl _ _) (advect_physical q),
    sweep_congr (EventuallyEq.refl _ _) (refSource_ae ε)]
  rfl

theorem sourceL_ae (hε : 0 < ε) (ht : 0 ≤ t) {Y : ℝ → D d}
    (hY : ContinuousOn Y (Icc 0 t)) :
    ∀ᵐ x : ℝ, IntegrableOn (source ε t x Y) (Ioo 0 t) ∧
      sourceL ε t (ambientPath Y) x = ∫ r in Ioo 0 t, source ε t x Y r := by
  filter_upwards [heatForcing_versions hε ht (ambientPath_cont hY)] with x hi
  have he : EqOn (source ε t x Y)
      (fun r => heatDensity ε (t-r) (ambientPath Y r) x) (Ioo 0 t) :=
    fun r hr => sourceTerm_integral hε (sub_pos.mpr hr.2) (Y r) x
  exact ⟨hi.1.congr_fun he.symm measurableSet_Ioo,
    hi.2.trans (setIntegral_congr_fun measurableSet_Ioo he.symm)⟩

/-- Precisely the integral and regularity conditions from the frozen definition.
For physical paths the ambient extension has disappeared from both equations. -/
theorem mild_iff_law (hε : 0 < ε) (η : ℝ) (q : D d) (Y : ℝ → D d) :
    Mild ε η q Y ↔ Y 0 = q ∧ ContinuousOn Y (Ici 0) ∧
      ∀ t : ℝ, 0 < t → integralLaw ε η q.val (ambientPath Y) t := by
  have hf : (fun r => drive (ambientPath Y r)) = fun r => feedback (Y r) :=
    funext fun r => drive_physical (Y r)
  constructor
  · rintro ⟨hy, hc, h⟩
    refine ⟨hy, hc, ?_⟩
    intro t ht
    obtain ⟨_, hs, he⟩ := h t ht
    constructor
    · apply Lp.ext
      refine (ref_sub_ae (Y t)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      filter_upwards [initialL_ae hε ht q, sourceL_ae hε ht.le (hc.mono Icc_subset_Ici_self), he]
        with x h₀ h₁ h₂
      simp only [Pi.add_apply, h₀, h₁.2, h₂.2.2.2]
    · rw [hf]
      exact hs
  · rintro ⟨hy, hc, h⟩
    refine ⟨hy, hc, ?_⟩
    intro t ht
    have hc' : ContinuousOn Y (Icc 0 t) := hc.mono Icc_subset_Ici_self
    obtain ⟨hv, hs⟩ := h t ht
    rw [hf] at hs
    refine ⟨((continuous_feedback d).comp_continuousOn hc').integrableOn_Icc.mono_set
      Ioo_subset_Icc_self, hs, ?_⟩
    have he := ref_sub_ae (Y t)
    change (Y t).val.fst - refExcess = _ at hv
    rw [hv] at he
    filter_upwards [he, Lp.coeFn_add (initialL ε t q.val) (sourceL ε t (ambientPath Y)),
      initialL_ae hε ht q, sourceL_ae hε ht.le hc'] with x hx h₀ h₁ h₂
    refine ⟨initialTerm_int hε ht q x, fun r hr => sourceTerm_int hε (sub_pos.mpr hr.2) _ x,
      h₂.1, ?_⟩
    rw [← hx, h₀, Pi.add_apply, h₁, h₂.2]

end PeriodicFronts
