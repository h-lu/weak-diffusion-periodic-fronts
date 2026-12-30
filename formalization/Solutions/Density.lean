module
public import Solutions.Drift
public import Solutions.HeatSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single continuous version of the density

All pointwise statements are made about the explicit regularized expression.
At every positive time this is a version of the L¹ excess plus the step.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε η t s T x : ℝ} {q : Ambient} {Q : ℝ → Ambient}

def raw (q : Ambient) (x : ℝ) := step x + q.fst x

def profile (ε : ℝ) (q : Ambient) (Q : ℝ → Ambient) (t x : ℝ) :=
  sweep (kernel ε t) (raw q) x + drift ε Q t x

theorem raw_sub (q : Ambient) :
    ((q.fst - refExcess : L1) : ℝ → ℝ) =ᵐ[volume] fun x => raw q x - ref x := by
  filter_upwards [Lp.coeFn_sub q.fst refExcess, refExcess_ae] with x hx he
  rw [hx, Pi.sub_apply, he, raw]
  ring

theorem raw_measurable (q : Ambient) : AEStronglyMeasurable (raw q) volume := by
  refine ((l1_integrable (q.fst - refExcess)).1.add ref_cont.aestronglyMeasurable).congr ?_
  filter_upwards [raw_sub q] with x hx
  simp only [Pi.add_apply, hx, sub_add_cancel]

theorem heat_raw_int (hε : 0 < ε) (ht : 0 < t) (q : Ambient) (x : ℝ) :
    Integrable (fun y => kernel ε t (x-y) * raw q y) := by
  have hi := sweep_integrand (heat_cont _ _).aestronglyMeasurable
    (heat_upper hε ht) (l1_integrable (q.fst - refExcess)) x
  have hj := (heat_int hε ht).comp_sub_left x |>.mul_bdd (c := 1)
    ref_cont.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact ref_abs y)
  refine (hi.add hj).congr ?_
  filter_upwards [raw_sub q] with y he
  simp only [Pi.add_apply, he, mul_sub, sub_add_cancel]

theorem heat_raw (hε : 0 < ε) (ht : 0 < t) (q : Ambient) (x : ℝ) :
    sweep (kernel ε t) (raw q) x = sweep (kernel ε t) (q.fst - refExcess : L1) x +
      sweep (kernel ε t) ref x := by
  have hi := heat_raw_int hε ht q x
  have hj := (heat_int hε ht).comp_sub_left x |>.mul_bdd (c := 1)
    ref_cont.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact ref_abs y)
  rw [sweep_congr (EventuallyEq.refl _ _) (raw_sub q)]
  simp only [sweep, mul_sub, integral_sub hi hj, sub_add_cancel]

theorem profile_ae (hε : 0 < ε) (ht : 0 < t) (hc : ContinuousOn Q (Icc 0 t))
    (he : (Q t).fst - refExcess = initialL ε t q + sourceL ε t Q) :
    profile ε q Q t =ᵐ[volume] raw (Q t) := by
  have hx := raw_sub (Q t)
  rw [he] at hx
  have h₀ := convL_version (heatL_ae hε ht) (EventuallyEq.refl _ ((q.fst-refExcess : L1) : ℝ → ℝ))
  filter_upwards [hx, Lp.coeFn_add (initialL ε t q) (sourceL ε t Q), h₀,
    heatForcing_versions hε ht.le hc] with x h₁ h₂ h₃ h₄
  have h₅ : sourceL ε t Q x = drift ε Q t x + (sweep (kernel ε t) ref x - ref x) := by
    rw [← refSource_time hε ht, drift, ← integral_add (signal_int hε ht.le hc x)
      (refSource_time_int hε t x)]
    exact h₄.2
  change initialL ε t q x = _ at h₃
  rw [h₂, Pi.add_apply, h₃, h₅] at h₁
  rw [profile, heat_raw hε ht]
  linarith

theorem ref_average_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A X : α → ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hA : Tendsto A l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => sweep (kernel ε (A i)) ref (X i)) l (𝓝 (sweep (kernel ε t) ref x)) := by
  rw [← average_eq hε ht]
  refine Tendsto.congr' ((hA.eventually_const_lt ht).mono fun i hi =>
    average_eq hε hi ref (X i)) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i z => kernel ε 1 z * ref (X i-√(A i)*z))
    (f := fun z => kernel ε 1 z * ref (x-√t*z)) (fun z => |kernel ε 1 z|) ?_ ?_
    (heat_int hε one_pos).abs ?_
  · exact Eventually.of_forall fun i =>
      (bounded_product (heat_int hε one_pos) ref_cont ref_abs _ _).1
  · refine Eventually.of_forall fun i => Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ref_abs _)
  exact Eventually.of_forall fun z => tendsto_const_nhds.mul
    ((ref_cont.tendsto _).comp (hX.sub (hA.sqrt.mul_const z)))

theorem profile_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A X : α → ℝ} (hε : 0 < ε) (hc : ContinuousOn Q (Icc 0 T)) (q : Ambient)
    (ht : t ∈ Ioc 0 T) (hu : ∀ᶠ i in l, A i ∈ Icc 0 T)
    (hA : Tendsto A l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => profile ε q Q (A i) (X i)) l (𝓝 (profile ε q Q t x)) := by
  rw [profile, heat_raw hε ht.1]
  have h₀ := heat_sweep_limit (v := fun _ => q.fst-refExcess) hε ht.1 hA tendsto_const_nhds hX
  have h₁ := ref_average_tendsto hε ht.1 hA hX
  have h₂ := drift_tendsto hε hc (Ioc_subset_Icc_self ht) hu hA hX
  refine ((h₀.add h₁).add h₂).congr' ?_
  filter_upwards [hA.eventually_const_lt ht.1] with i hi
  rw [profile, heat_raw hε hi]

theorem profile_cont (hε : 0 < ε) (hc : ContinuousOn Q (Icc 0 T)) (q : Ambient) :
    ContinuousOn (Function.uncurry (profile ε q Q)) (Ioc 0 T ×ˢ (univ : Set ℝ)) := by
  intro p hp
  refine profile_tendsto hε hc q hp.1 ?_ continuous_fst.continuousWithinAt
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact Ioc_subset_Icc_self hy.1

theorem profile_cont_x (hε : 0 < ε) (hc : ContinuousOn Q (Icc 0 T))
    (ht : t ∈ Ioc 0 T) (q : Ambient) : Continuous (profile ε q Q t) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    profile_tendsto hε hc q ht (Eventually.of_forall fun _ => Ioc_subset_Icc_self ht)
      tendsto_const_nhds tendsto_id


theorem HeatSegment.profile_version (h : HeatSegment ε q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) : profile ε q Q t =ᵐ[volume] raw (Q t) := by
  apply profile_ae hε ht.1 (h.mono ht.2).1
  simpa only [freeL, ite_eq_right ht.1.ne'] using h.free_density (Ioc_subset_Icc_self ht)

theorem HeatSegment.profile_flux (h : HeatSegment ε q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) : (advect (Q t) : ℝ → ℝ) =ᵐ[volume]
      fun y => F (Q t).snd * mobility (profile ε q Q t y) := by
  filter_upwards [h.profile_version hε ht, advect_ae (Q t)] with x hx hx'
  rw [hx, hx', raw]

theorem HeatSegment.profile_restart (h : HeatSegment ε q Q T) (hε : 0 < ε)
    (hs : 0 < s) (ht : 0 < t) (hu : s+t ≤ T) (x : ℝ) :
    profile ε q Q (s+t) x =
      sweep (kernel ε t) (profile ε q Q s) x + drift ε (fun r => Q (s+r)) t x := by
  have hv : s+t ∈ Ioc 0 T := ⟨add_pos hs ht, hu⟩
  have hw : t ∈ Ioc 0 t := ⟨ht,le_rfl⟩
  have hz : s ∈ Ioc 0 T := ⟨hs, (le_add_of_nonneg_right ht.le).trans hu⟩
  have hr := h.restart hε hs.le hu
  have he := (h.profile_version hε hv).trans (hr.profile_version hε hw).symm
  have hh := Measure.eq_of_ae_eq he (profile_cont_x hε h.1 hv _) (profile_cont_x hε hr.1 hw _)
  rw [hh, sweep_congr (EventuallyEq.refl _ _) (h.profile_version hε hz)]
  rfl

theorem OnSegment.profile_version (h : OnSegment ε η q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) : profile ε q Q t =ᵐ[volume] raw (Q t) :=
  h.heat.profile_version hε ht

theorem OnSegment.profile_flux (h : OnSegment ε η q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) : (advect (Q t) : ℝ → ℝ) =ᵐ[volume]
      fun y => F (Q t).snd * mobility (profile ε q Q t y) :=
  h.heat.profile_flux hε ht

theorem OnSegment.profile_restart (h : OnSegment ε η q Q T) (hε : 0 < ε)
    (_hη : 0 < η) (hs : 0 < s) (ht : 0 < t) (hu : s+t ≤ T) (x : ℝ) :
    profile ε q Q (s+t) x =
      sweep (kernel ε t) (profile ε q Q s) x + drift ε (fun r => Q (s+r)) t x :=
  h.heat.profile_restart hε hs ht hu x

end PeriodicFronts
