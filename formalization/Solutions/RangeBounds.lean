module
public import Solutions.LocalDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Control of violations of the physical bounds

The heat average cannot enlarge a constant interval about 1/2. Compact
sets of L¹ excess states give uniform spatial decay after one fixed heat
step. This prevents extrema of the violation from escaping to infinity.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε η M t T d δ : ℝ} {Q : ℝ → Ambient}

def violation (v : ℝ) := |v-1/2| - 1/2

theorem continuous_violation : Continuous violation := by unfold violation; fun_prop

theorem violation_le {v : ℝ} : violation v ≤ M ↔ -M ≤ v ∧ v ≤ 1+M := by
  rw [violation, sub_le_iff_le_add, abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem violation_range {v : ℝ} : violation v ≤ 0 ↔ v ∈ Icc (0 : ℝ) 1 := by
  simp only [violation_le, neg_zero, add_zero, mem_Icc]

theorem violation_add (v e : ℝ) : violation (v+e) ≤ violation v + |e| := by
  unfold violation
  rw [add_sub_right_comm]
  linarith [abs_add_le (v-1/2) e]

theorem violation_heat (hε : 0 < ε) (ht : 0 < t) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y, violation (f y) ≤ M) (x : ℝ) :
    violation (sweep (kernel ε t) f x) ≤ M := by
  have ha : ∀ᵐ y, |f y-1/2| ≤ M + 1/2 := hb.mono fun _ h => sub_le_iff_le_add.mp h
  have hc : ∀ᵐ y, ‖f y‖ ≤ 1 + M := by
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(violation_le.mp hy).1], (violation_le.mp hy).2⟩
  have hi := (heat_int hε ht).comp_sub_left x
  have he : sweep (kernel ε t) (fun y => f y - 1/2) x = sweep (kernel ε t) f x - 1/2 := by
    simp only [sweep, mul_sub]
    rw [integral_sub (hi.mul_bdd hf hc) (hi.mul_const _),
      integral_mul_const, integral_sub_left_eq_self, heat_mass hε ht, one_mul]
  have hv := sweep_pointwise (heat_int hε ht) (hf.sub aestronglyMeasurable_const) ha x
  change |sweep (kernel ε t) (fun y => f y - 1/2) x| ≤ _ at hv
  rw [he, heat_norm hε ht, one_mul] at hv
  exact sub_le_iff_le_add.mpr hv

theorem violation_ref (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    violation (sweep (kernel ε t) ref x) ≤ 0 :=
  violation_heat hε ht ref_cont.aestronglyMeasurable (Eventually.of_forall fun y =>
    violation_range.mpr ⟨(ref_bounds y).1.le, (ref_bounds y).2.le⟩) x

/-- Uniform vanishing after smoothing an L¹ compactum. -/
theorem heat_compact_tail (hε : 0 < ε) (ht : 0 < t) {K : Set L1} (hK : IsCompact K)
    (hδ : 0 < δ) :
    ∃ S : Set ℝ, IsCompact S ∧ ∀ x ∉ S, ∀ u ∈ K, |sweep (kernel ε t) u x| < δ := by
  have hc : ∀ u : L1, Tendsto (fun p : ℝ × L1 => sweep (kernel ε t) p.2 p.1)
      (cocompact ℝ ×ˢ 𝓝 u) (𝓝 0) := by
    intro u
    let k : ℝ → ℝ := fun _ => 0
    have he : sweep k u 0 = 0 := by simp [sweep,k]
    rw [← he]
    have : (cocompact ℝ).IsCountablyGenerated := by
      rw [cocompact_eq_atBot_atTop]; infer_instance
    have hk := sweep_limit (l := cocompact ℝ ×ˢ 𝓝 u) (v := Prod.snd)
      (K := fun p : ℝ × L1 => fun y => kernel ε t (p.1+y)) (k := k)
      (C := 1 / √(4*π*ε*t)) (z := fun _ => 0) tendsto_snd
      (tendsto_const_nhds (x := (0 : ℝ))) (Eventually.of_forall fun p =>
        ⟨(heat_cont ε t).comp (continuous_const.add continuous_id'), fun y => heat_upper hε ht _⟩)
      (fun y => by
        suffices h : Tendsto (fun x => kernel ε t (x+(0-y))) (cocompact ℝ) (𝓝 0) from
          h.comp tendsto_fst
        rw [cocompact_eq_atBot_atTop, tendsto_sup]
        exact ⟨(heat_atBot hε ht).comp (tendsto_atBot_add_const_right _ _ tendsto_id),
          (heat_atTop hε ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)⟩)
    simpa only [sweep, zero_sub, ← sub_eq_add_neg] using hk
  let S := {p : ℝ × L1 | |sweep (kernel ε t) p.2 p.1| < δ}
  have hs : S ∈ cocompact ℝ ×ˢ 𝓝ˢ K := by
    refine hK.mem_prod_nhdsSet_of_forall (fun u _ => ?_)
    exact (hc u).abs.eventually_lt_const (by simpa using hδ)
  obtain ⟨V,hV,hv⟩ := mem_prod_iff_right.mp hs
  obtain ⟨A,hA,ha⟩ := mem_cocompact.mp hv
  exact ⟨A,hA,fun x hx u hu => ha hx u (subset_of_mem_nhdsSet hV hu)⟩


theorem HeatSegment.violation_compact {q : D d} (h : HeatSegment ε q.val Q T)
    (hε : 0 < ε) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, δ ≤ violation (profile ε q.val Q t x) → (t,x) ∈ K := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
  let w := fun a => (heatCost ε * (2 * √a)) * (7*M/4)
  have hw : Continuous w := by unfold w; fun_prop
  have hz : w 0 = 0 := by simp [w]
  obtain ⟨c,hc,hc'⟩ := Metric.mem_nhds_iff.mp
    ((hw.tendsto 0).eventually_lt_const (show w 0 < δ/2 by rw [hz]; linarith))
  let a := min T (c/2)
  have ha : 0 < a := lt_min hT (half_pos hc)
  have hv : ∀ r ∈ Ioc 0 a, w r < δ/2 := by
    intro r hr
    refine hc' ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact (hr.2.trans (min_le_right _ _)).trans_lt (half_lt_self hc)
  have hb : ∀ r ∈ Icc 0 T, |(Q r).snd| ≤ M :=
    fun r hr => (ambient_snd_le _).trans (hM r hr)
  have he : ContinuousOn (fun r => (Q r).fst - refExcess) (Icc 0 T) :=
    ((WithLp.continuous_fst 1 L1 ℝ).comp_continuousOn h.1).sub continuousOn_const
  obtain ⟨S,hS,hs⟩ := heat_compact_tail hε ha (isCompact_Icc.image_of_continuousOn he)
    (half_pos hδ)
  refine ⟨Icc a T ×ˢ S, isCompact_Icc.prod hS, fun p hp => ⟨⟨ha.trans_le hp.1.1,hp.1.2⟩,
    mem_univ _⟩, ?_⟩
  intro t ht x hx
  have hat : a < t := by
    by_contra! h'
    have hi := violation_heat hε ht.1 (raw_measurable q.val)
      ((data_range q).mono fun _ h => violation_range.mpr h) x
    have hd := (drift_bound hε ht.1.le (h.mono ht.2).1
      (fun r hr => hb r (Icc_subset_Icc_right ht.2 hr)) x).trans_lt (hv t ⟨ht.1,h'⟩)
    have hj := (violation_add _ _).trans (add_le_add hi hd.le)
    exact (by linarith : 0 + δ/2 < δ).not_ge (hx.trans hj)
  refine ⟨⟨hat.le,ht.2⟩, ?_⟩
  by_contra hn
  have hu : t-a ∈ Ioc 0 T := ⟨sub_pos.mpr hat,(sub_le_self _ ha.le).trans ht.2⟩
  have hr := h.restart hε hu.1.le (show t-a+a ≤ T by linarith [ht.2])
  have hd := (drift_bound hε ha.le hr.1
    (fun r hr => hb (t-a+r) ⟨add_nonneg hu.1.le hr.1, by linarith [hr.2,ht.2]⟩) x).trans_lt
    (hv a ⟨ha,le_rfl⟩)
  have hi := hs x hn _ (mem_image_of_mem _ (Ioc_subset_Icc_self hu))
  have hv' := h.profile_restart hε hu.1 ha (by linarith [ht.2]) x
  rw [sub_add_cancel, sweep_congr (EventuallyEq.refl _ _) (h.profile_version hε hu),
    heat_raw hε ha, add_comm (sweep _ (_ - _ : L1) _)] at hv'
  rw [hv'] at hx
  have h₁ := (violation_add _ _).trans (add_le_add (violation_ref hε ha x) hi.le)
  have h₃ := (violation_add _ _).trans_lt (add_lt_add_of_le_of_lt h₁ hd)
  exact (by linarith : ¬ δ < 0 + δ/2 + δ/2) (hx.trans_lt h₃)

theorem OnSegment.violation_compact {q : D d} (h : OnSegment ε η q.val Q T)
    (hε : 0 < ε) (_hη : 0 < η) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, δ ≤ violation (profile ε q.val Q t x) → (t,x) ∈ K :=
  h.heat.violation_compact hε hT hδ

end PeriodicFronts
