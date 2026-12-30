module
public import Solutions.HeatTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity of integrals up to the current time

Use time lag as integration variable to keep the singularity fixed. The
dominant function may have an integrable singularity at lag zero.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε η t T : ℝ} {Q : ℝ → Ambient}

theorem lag_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {a : α → ℝ} {K : α → ℝ → E} {k : ℝ → E} {w : ℝ → ℝ}
    (ht : t ≤ T) (ha : Tendsto a l (𝓝 t)) (hu : ∀ᶠ i in l, a i ≤ T)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (K i) (volume.restrict (Ioo 0 (a i))))
    (hw : IntegrableOn w (Ioo 0 T)) (hw' : ∀ s ∈ Ioo 0 T, 0 ≤ w s)
    (hb : ∀ᶠ i in l, ∀ s ∈ Ioo 0 (a i), ‖K i s‖ ≤ w s)
    (hc : ∀ s ∈ Ioo 0 t, Tendsto (fun i => K i s) l (𝓝 (k s))) :
    Tendsto (fun i => ∫ s in Ioo 0 (a i), K i s) l (𝓝 (∫ s in Ioo 0 t, k s)) := by
  let G := fun i => (Ioo 0 (a i)).indicator (K i)
  have he : (fun i => ∫ s in Ioo 0 T, G i s) =ᶠ[l] (fun i => ∫ s in Ioo 0 (a i), K i s) := by
    filter_upwards [hu] with i hi
    unfold G
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hi)]
  have hg : (∫ s in Ioo 0 T, (Ioo 0 t).indicator k s) = ∫ s in Ioo 0 t, k s := by
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht)]
  rw [← hg]
  refine Tendsto.congr' he (tendsto_integral_filter_of_dominated_convergence
    (F := G) (f := (Ioo 0 t).indicator k) w ?_ ?_ hw ?_)
  · filter_upwards [hm, hu] with i hi hi'
    unfold G
    rwa [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hi')]
  · filter_upwards [hb] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    unfold G
    by_cases h : s ∈ Ioo 0 (a i)
    · rw [indicator_of_mem h]; exact hi s h
    rw [indicator_of_notMem h, norm_zero]
    exact hw' s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ne _ t] with s hs hst
    rcases lt_or_gt_of_ne hst with h|h
    · have hs' : s ∈ Ioo 0 t := ⟨hs.1, h⟩
      rw [indicator_of_mem hs']
      refine (hc s hs').congr' ?_
      filter_upwards [ha.eventually (lt_mem_nhds h)] with i hi
      exact (indicator_of_mem (show s ∈ Ioo 0 (a i) from ⟨hs.1, hi⟩) _).symm
    · rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun hs => h.not_ge hs.2.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha.eventually (gt_mem_nhds h)] with i hi
      exact (indicator_of_notMem (show s ∉ Ioo 0 (a i) from fun hs => hi.not_ge hs.2.le) _).symm

theorem history_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo 0 T)) (hw' : ∀ s ∈ Ioo 0 T, 0 ≤ w s)
    (hb : ∀ s ∈ Ioo 0 T, ∀ r ∈ Icc 0 T, ‖G s r‖ ≤ w s)
    (h : ContinuousOn (Function.uncurry G) (Ioo 0 T ×ˢ Icc 0 T)) :
    ContinuousOn (fun t => ∫ r in Ioo 0 t, G (t-r) r) (Icc 0 T) := by
  have hs : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioo 0 t, (s,t-s) ∈ Ioo 0 T ×ˢ Icc 0 T :=
    fun t ht s hs => ⟨⟨hs.1, hs.2.trans_le ht.2⟩, sub_nonneg.mpr hs.2.le,
      (sub_le_self _ hs.1.le).trans ht.2⟩
  suffices hv : ContinuousOn (fun t => ∫ s in Ioo 0 t, G s (t-s)) (Icc 0 T) by
    apply hv.congr
    intro t ht
    dsimp only
    rw [← reverse_time ht.1 (fun s => G s (t-s))]
    simp only [sub_sub_cancel]
  intro t ht
  refine lag_limit (K := fun t s => G s (t-s)) (k := fun s => G s (t-s))
    ht.2 continuousWithinAt_id.tendsto (by filter_upwards [self_mem_nhdsWithin] with r hr; exact hr.2)
    ?_ hw hw' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
      (hs r hr)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun s H => hb s (hs r hr s H).1 _ (hs r hr s H).2
  · intro s H
    refine (h (s,t-s) (hs t ht s H)).tendsto.comp (f := fun r => (s,r-s))
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds (continuousWithinAt_id.tendsto.sub_const s), ?_⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds H.2)] with r hr hr'
    exact hs r hr s ⟨H.1, hr'⟩


theorem sourceL_cont (hε : 0 < ε) (hT : 0 ≤ T) (hQ : ContinuousOn Q (Icc 0 T)) :
    ContinuousOn (fun t => sourceL ε t Q) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_advect.comp_continuousOn hQ)
  have hC' := (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr hT))
  have hcost := heatCost_pos hε
  have hi := ((root_int hT (heatCost ε)).1.mul_const C).add
    (integrableOn_const (C := ‖refSource ε‖) measure_Ioo_lt_top.ne)
  refine history_cont (G := fun s r => heatForcing ε s (Q r)) hi ?_ ?_ ?_
  · intro s hs; simp only [Pi.add_apply]; positivity
  · intro s hs r hr
    exact (heatForcing_norm hε hs.1 _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hC r hr) (by positivity)) le_rfl)
  · intro p hp
    exact heatForcing_tendsto hε hp.1.1 continuous_fst.continuousWithinAt
      ((hQ.comp (continuous_snd.continuousOn (s := Ioo 0 T ×ˢ Icc 0 T)) (fun x hx => hx.2)) p hp)

theorem drive_integral_cont (hT : 0 ≤ T) (hQ : ContinuousOn Q (Icc 0 T)) :
    ContinuousOn (fun t => ∫ r in Ioo 0 t, drive (Q r)) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_drive.comp_continuousOn hQ)
  have hC' := (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr hT))
  refine history_cont (G := fun _ r => drive (Q r))
    (integrableOn_const (C := C) measure_Ioo_lt_top.ne) (fun _ _ => hC')
    (fun _ _ r hr => hC r hr) ?_
  exact (continuous_drive.comp_continuousOn hQ).comp continuous_snd.continuousOn
    (fun _ h => h.2)

theorem advance_cont (hε : 0 < ε) (hT : 0 ≤ T) (η : ℝ) (q : Ambient)
    (hQ : ContinuousOn Q (Icc 0 T)) :
    ContinuousOn (advance ε η q Q) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => freeL ε t q) (Icc 0 T) :=
    (heatAction_cont (by simp) hε _).continuousOn.congr (fun _ ht => freeL_eq hε ht.1 q)
  exact (WithLp.prod_continuous_toLp 1 L1 ℝ).comp_continuousOn
    ((continuousOn_const.add (hc.add (sourceL_cont hε hT hQ))).prodMk
      (continuousOn_const.add (continuousOn_const.mul (drive_integral_cont hT hQ))))

end PeriodicFronts
