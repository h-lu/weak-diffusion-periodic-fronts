module
public import Solutions.SpatialEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral balance laws and the physical observation

Integrate on finite rectangles before sending the left boundary to −∞.
The boundary flux vanishes there by the spatial limits and bounded
convergence on each compact positive-time interval.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε η d a b s t : ℝ} {u v w : ST} {A : ℝ → ℝ}

theorem rectangle_balance (hs : 0 < s) (ht : s ≤ t) (ha : a ≤ b)
    (hu : OnStrips u)
    (hw : ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ (univ : Set ℝ)))
    (hd : ∀ r, 0 < r → ∀ x, HasDerivAt (fun z => u z x) (w r x) r)
    (he : SpatialDeriv v w) :
    (∫ x in a..b, u t x) - (∫ x in a..b, u s x) =
      ∫ r in s..t, v r b - v r a := by
  have hc := hw.mono (show Icc s t ×ˢ Icc a b ⊆ Ioi 0 ×ˢ univ from
    fun _ h => ⟨hs.trans_le h.1.1,mem_univ _⟩)
  have hi : Integrable (Function.uncurry w)
      ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hx : ∀ r ∈ Ioc s t, (∫ x in Ioc a b, w r x) = v r b - v r a := by
    intro r hr
    have h' := hs.trans hr.1
    have hc' : Continuous (w r) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (hw.continuousAt (prod_mem_nhds (Ioi_mem_nhds h') univ_mem)).comp
        (f := fun z => (r,z)) (by fun_prop : ContinuousAt (fun z => (r,z)) x)
    rw [← intervalIntegral.integral_of_le ha]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he r h' x)
      (hc'.intervalIntegrable _ _)
  have hy : ∀ x, (∫ r in Ioc s t, w r x) = u t x - u s x := by
    intro x
    have hc' : ContinuousOn (fun r => w r x) (Icc s t) :=
      hw.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hs.trans_le hr.1,mem_univ _⟩)
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => u r x) (fun r hr => hd r (hs.trans_le ((uIcc_of_le ht) ▸ hr : r ∈ Icc s t).1) x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  rw [intervalIntegral.integral_of_le ht,
    ← setIntegral_congr_fun measurableSet_Ioc hx, integral_integral_swap hi,
    intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
  simp_rw [hy]
  exact (integral_sub ((hu.space (hs.trans_le ht)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hu.space hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).symm

def boundaryFlux (ε : ℝ) (A : ℝ → ℝ) (u : ST) : ST :=
  fun t x => flux A u t x + ε * spatialD u t x

theorem boundaryFlux_strips (hA : ContinuousOn A (Ioi 0)) (hu : SpatialRegular u) (ε : ℝ) :
    OnStrips (boundaryFlux ε A u) := by
  have hh := flux_strips hA hu.zero
  refine ⟨hh.cont.add (continuousOn_const.mul hu.one.cont), ?_⟩
  intro a b ha
  obtain ⟨C,hC,hc⟩ := hh.bounded a b ha
  obtain ⟨D,hD,hd⟩ := hu.one.bounded a b ha
  refine ⟨C+|ε| * D,by positivity,fun t ht x => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul]
  exact add_le_add (hc t ht x) (mul_le_mul_of_nonneg_left (hd t ht x) (abs_nonneg _))

theorem boundaryFlux_deriv (hu : SpatialRegular u) (ε : ℝ) (A : ℝ → ℝ) :
    SpatialDeriv (boundaryFlux ε A u) (pdeRate ε A u) := by
  intro t ht x
  exact (flux_deriv A hu.dx t ht x).add ((hu.dxx t ht x).const_mul ε)


theorem boundaryFlux_atBot (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    Tendsto (boundaryFlux ε (amplitude hε hη q) (evolveN hε hη q) t) atBot (𝓝 0) := by
  have h₀ := (evolveN_ends hε hη q ht).1
  have h₁ := (evolveN_slope_ends hε hη q ht).1
  unfold boundaryFlux flux spatialD
  simpa only [zero_mul,mul_zero,add_zero] using
    ((h₀.mul (h₀.const_sub 1)).const_mul (amplitude hε hη q t)).add (h₁.const_mul ε)

theorem left_integral_limit (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    Tendsto (fun a => ∫ x in a..(0 : ℝ), evolveN hε hη q t x) atBot
      (𝓝 (∫ x in Iio (0 : ℝ), density (evolveD hε hη q t) x)) := by
  have he := evolveN_ae hε hη q ht
  have hi := (observe_integrable (evolveD hε hη q t)).congr (ae_restrict_of_ae he.symm)
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at hi
  rw [← integral_congr_ae (ae_restrict_of_ae he), Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact intervalIntegral_tendsto_integral_Iic _ hi tendsto_id

theorem boundaryFlux_integral_limit (hs : 0 < s) (ht : s ≤ t) (hv : OnStrips v)
    (he : ∀ r, 0 < r → Tendsto (v r) atBot (𝓝 0)) :
    Tendsto (fun a => ∫ r in s..t, v r a) atBot (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hv.bounded s t hs
  have hc : ∀ a : ℝ, ContinuousOn (fun r => v r a) (Icc s t) := fun a r hr =>
    (hv.time (hs.trans_le hr.1) a).continuousWithinAt
  simp_rw [intervalIntegral.integral_of_le ht]
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc s t))
      (F := fun a r => v r a) (f := fun _ => 0) (fun _ => C)
      (Eventually.of_forall fun a => ((hc a).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc) (Eventually.of_forall fun a => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs]; exact hb r (Ioc_subset_Icc_self hr) a)
      (integrableOn_const measure_Ioc_lt_top.ne)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => he r (hs.trans hr.1)))

theorem observation_balance (hε : 0 < ε) (hη : 0 < η) (q : D d) (hs : 0 < s) (ht : s ≤ t) :
    observe (evolveD hε hη q t) - observe (evolveD hε hη q s) =
      4 * ∫ r in s..t, boundaryFlux ε (amplitude hε hη q) (evolveN hε hη q) r 0 := by
  let n := evolveN hε hη q
  let A := amplitude hε hη q
  let v := boundaryFlux ε A n
  have hu := evolveN_regular hε hη q
  have hA : ContinuousOn A (Ioi 0) := (amplitude_cont hε hη q).mono Ioi_subset_Ici_self
  have hv := boundaryFlux_strips hA hu ε
  have hi : ∀ a : ℝ, IntervalIntegrable (fun r => v r a) volume s t := fun a =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((show ContinuousOn (fun r => v r a) (Icc s t) from fun r hr =>
        (hv.time (hs.trans_le hr.1) a).continuousWithinAt).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  have hh := boundaryFlux_integral_limit hs ht hv (fun _ hr => boundaryFlux_atBot hε hη q hr)
  have hz := (left_integral_limit hε hη q (hs.trans_le ht)).sub (left_integral_limit hε hη q hs)
  have he : Tendsto (fun a => (∫ x in a..(0 : ℝ), n t x) - (∫ x in a..(0 : ℝ), n s x))
      atBot (𝓝 (∫ r in s..t, v r 0)) := by
    have hh' := hh.const_sub (∫ r in s..t, v r 0)
    rw [sub_zero] at hh'
    refine hh'.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
    rw [rectangle_balance (v := v) hs ht ha hu.zero (hu.pdeRate_cont ε hA)
      (fun _ hr x => evolveN_time hε hη q hr x) (boundaryFlux_deriv hu ε A),
      intervalIntegral.integral_sub (hi 0) (hi a)]
  rw [observe, observe, ← mul_sub, tendsto_nhds_unique hz he]


/-- Equation (2.1), including the boundary gradient of the true whole-line solution. -/
theorem observation_deriv (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    HasDerivAt (fun s => observe (evolveD hε hη q s))
      (4 * F (field (evolveD hε hη q t)) * evolveN hε hη q t 0 * (1-evolveN hε hη q t 0)
        + 4 * ε * deriv (evolveN hε hη q t) 0) t := by
  let v := boundaryFlux ε (amplitude hε hη q) (evolveN hε hη q)
  have hv : OnStrips v := boundaryFlux_strips ((amplitude_cont hε hη q).mono Ioi_subset_Ici_self)
    (evolveN_regular hε hη q) _
  have hc : ContinuousOn (fun r => v r 0) (Ioi 0) := fun _ hr =>
    (hv.time hr _).continuousWithinAt
  have hs := half_pos ht
  have hs' := half_lt_self ht
  have hi : IntervalIntegrable (fun r => v r 0) volume (t/2) t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs'.le).mpr
      ((hc.mono (show Icc (t/2) t ⊆ Ioi 0 from fun r hr => hs.trans_le hr.1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  have hd := ((intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ ht) (hv.time ht 0)).const_mul 4).add_const
      (observe (evolveD hε hη q (t/2)))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold v boundaryFlux flux spatialD amplitude
    ring
  filter_upwards [eventually_gt_nhds hs'] with r hr
  exact sub_eq_iff_eq_add.mp (observation_balance hε hη q hs hr.le)

end PeriodicFronts
