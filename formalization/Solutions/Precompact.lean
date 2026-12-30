module
public import Solutions.CompleteData
public import Solutions.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strong precompactness at positive times for arbitrary physical initial data

The last fixed time interval upgrades compactness in D to compactness in X.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η a t M : ℝ} {Y : ℝ → D d} {E : ℝ → ℝ} {U : Evolution d}

theorem Plan.Prescribed.uniform_slope (h : Prescribed ε E Y) (hε : 0 < ε)
    (hM : 0 ≤ M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M) (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ici a, ∀ x, |spatialD (scalarN ε Y) t x| ≤ L := by
  obtain ⟨C,hC,hc⟩ := short_slope hε ha (show 0 ≤ 7*M by positivity)
  refine ⟨C/√a,by positivity,?_⟩
  intro t ht
  have ht' := ha.trans_le (show a ≤ t from ht)
  have hs := sub_nonneg.mpr (show a ≤ t from ht)
  have hr := h.restart hε hs
  have he : scalarN ε Y t = scalarN ε (fun s => Y (t-a+s)) a := by
    refine Measure.eq_of_ae_eq ((h.version hε ht').trans ?_)
      ((h.regular hε).contDiff ht').continuous ((hr.regular hε).contDiff ha).continuous
    have hv := hr.version hε ha
    rw [sub_add_cancel] at hv
    exact hv.symm
  unfold spatialD
  rw [he]
  refine hc _ _ hr.coeff_cont ?_ (hr.regular hε) (fun _ hs => hr.bounds hε hs)
    (hr.restarts hε) _ ⟨ha,le_rfl⟩
  intro r hrr
  rw [coeff,F,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 7)]
  exact mul_le_mul_of_nonneg_left (hb _ (add_nonneg hs hrr.1.le)) (by norm_num)

theorem Plan.Prescribed.precompact (h : Prescribed ε E Y) (hε : 0 < ε)
    (hM : 0 < M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M)
    (ha : 0 < a) : IsCompact (closure (Y '' Ici a)) := by
  have ht := (h.tight hε hM hb).mono (image_mono (Ici_subset_Ioi.mpr ha))
  obtain ⟨L,hL,hl⟩ := h.uniform_slope hε hM.le (fun t ht => (hb t ht).1) ha
  apply ht.compact (M := M) _ hL
  · rintro _ ⟨t,ht,rfl⟩
    have hp := ha.trans_le (show a ≤ t from ht)
    exact ⟨_,h.version hε hp,h.bounds hε hp,fun x y =>
      slope_bound ((h.regular hε).dx _ hp) (hl t ht) y x⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (hb _ (ha.le.trans ht)).1

theorem evolveD_precompact (hε : 0 < ε) (hη : 0 < η) (q : D d) (ha : 0 < a) :
    IsCompact (closure (evolveD hε hη q '' Ici a)) := by
  obtain ⟨M,hM,hm⟩ := evolveD_bounded hε hη q
  exact (evolveD_mild hε hη q).prescribed.precompact hε hM hm ha

theorem Plan.Flow.base_positive (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (q : D d) (ht : 0 < t) : base (U q t) = evolveD hε hη q t := by
  rw [wellPosed_unique h.1 hε hη q ht,evolveX_base hε hη q ht]

theorem Plan.Flow.precompact (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (q : D d) (ha : 0 < a) : IsCompact (closure (U q '' Ici a)) := by
  have hp := half_pos ha
  have hc := (evolveD_precompact hε hη q hp).image (h.2.2.1 _ hp)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨t,ht,rfl⟩
  have hs : a/2 ≤ t-a/2 := by linarith only [show a ≤ t from ht]
  refine ⟨base (U q (t-a/2)),?_,?_⟩
  · rw [h.base_positive hε hη _ (hp.trans_le hs)]
    exact subset_closure (mem_image_of_mem _ hs)
  · exact (h.2.2.2.1 q _ _ (hp.trans_le hs) hp.le).trans
      (congrArg _ (sub_add_cancel _ _))

end PeriodicFronts
