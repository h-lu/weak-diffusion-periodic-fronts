module
public import Solutions.FluxDifferences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duhamel estimate for spatial differences of the true density

The estimates here retain the whole spatial integral. Only the physical
range, the field and the requested difference size enter the nonlinear term.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter Real
open scoped Topology
set_option autoImplicit false
variable {d ε η s t h M K : ℝ} {n : ℕ} {v : ST}

theorem diffN_integral {μ : Measure ℝ} (h : ℝ) (n : ℕ)
    (hi : ∀ x, Integrable (fun r => v r x) μ) :
    (∀ x, Integrable (fun r => diffN h n (v r) x) μ) ∧
      diffN h n (fun x => ∫ r, v r x ∂μ) = (fun x => ∫ r, diffN h n (v r) x ∂μ) := by
  induction n with
  | zero => exact ⟨hi,rfl⟩
  | succ n ih =>
    refine ⟨fun x => (ih.1 (x+h)).sub (ih.1 x), ?_⟩
    rw [diffN_succ, ih.2]
    funext x
    simp only [inc,diffN_succ, integral_sub (ih.1 (x+h)) (ih.1 x)]

theorem diffN_cont {I : Set ℝ} (h : ℝ) (n : ℕ)
    (hc : ContinuousOn (Function.uncurry v) (I ×ˢ (univ : Set ℝ))) :
    ContinuousOn (Function.uncurry fun r => diffN h n (v r)) (I ×ˢ (univ : Set ℝ)) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    refine (ih.comp (f := fun p : ℝ × ℝ => (p.1,p.2+h))
      ((continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        (s := I ×ˢ (univ : Set ℝ)))
      (fun p hp => ⟨hp.1,mem_univ _⟩)).sub ih

def diffSize (h : ℝ) (n : ℕ) (q : D d) := size₂ (diffN h n (density q))

theorem diffSize_nn (h : ℝ) (n : ℕ) (q : D d) : 0 ≤ diffSize h n q := size₂_nn _

theorem diffSize_bound (hh : 0 < h) (hn : n = 1 ∨ n = 2) (q : D d) :
    Bound₂ (diffN h n (density q)) (diffSize h n q) :=
  ⟨diffN_density₂ q hh (by omega),le_rfl⟩

theorem diffN_signal (hε : 0 < ε) (ht : 0 < t) (hh : 0 < h)
    (hn : n = 1 ∨ n = 2) {q : D d} (hM : |F (field q)| ≤ M)
    (hk : diffSize h n q ≤ K) :
    Bound₂ (diffN h n (signal ε t q.val)) (heatCost ε / √t * (13*M*K)) := by
  have hf := diffN_congr (advect_physical q) h n
  have hb := (advective_diffN q hh hn).congr hf.symm
  have h₁ : Bound₂ (diffN h n (advect q.val)) (13*M*K) := by
    apply hb.weaken
    have hm := (abs_nonneg _).trans hM
    have hs := diffSize_nn h n q
    change 13 * |F (field q)| * diffSize h n q ≤ _
    gcongr
  have hm := (Lp.stronglyMeasurable (advect q.val)).measurable
  unfold signal
  rw [diffN_sweep (heatX_int hε ht) hm (advect_bound _)]
  exact h₁.heatX (diffN_meas hm _ _) hε ht

def nonlinearCost (ε M t : ℝ) := heatCost ε * (2 * √t) * (13*M)

theorem diffN_drift (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (hh : 0 < h)
    (hn : n = 1 ∨ n = 2)
    (hM : ∀ r ∈ Ioo 0 t, |amplitude hε hη q r| ≤ M)
    (hk : ∀ r ∈ Ioo 0 t, diffSize h n (evolveD hε hη q r) ≤ K) :
    Bound₂ (diffN h n (drift ε (ambientFlow hε hη q.val) t)) (nonlinearCost ε M t * K) := by
  let Q := ambientFlow hε hη q.val
  let v : ST := fun r => signal ε (t-r) (Q r)
  have hc : ContinuousOn Q (Icc 0 t) := (ambientFlow_segment hε hη _ ht.le).1
  have hv : ContinuousOn (Function.uncurry v) (Ioo 0 t ×ˢ (univ : Set ℝ)) := by
    intro p hp
    have h := hc.comp (continuous_fst.continuousOn (s := Ioo 0 t ×ˢ (univ : Set ℝ)))
      (fun _ h => Ioo_subset_Icc_self h.1)
    exact signal_tendsto hε (sub_pos.mpr hp.1.2) (continuous_fst.continuousWithinAt.tendsto.const_sub t)
      (h _ hp) continuous_snd.continuousWithinAt
  have hm : AEStronglyMeasurable (Function.uncurry fun r => diffN h n (v r))
      ((volume.restrict (Ioo 0 t)).prod volume) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      (diffN_cont h n hv).aestronglyMeasurable (μ := volume.prod volume)
        (measurableSet_Ioo.prod MeasurableSet.univ)
  obtain ⟨hi,he⟩ := singular_scaled ht.le (heatCost ε)
  have hv' : drift ε Q t = fun x => ∫ r in Ioo 0 t, v r x := rfl
  change Bound₂ (diffN h n (drift ε Q t)) _
  rw [hv', (diffN_integral (v := v) h n (signal_int hε ht.le hc)).2]
  have hb := bound₂_integral hm (hi.mul_const (13*M*K)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact diffN_signal (q := evolveD hε hη q r) hε (sub_pos.mpr hr.2) hh hn (hM r hr) (hk r hr))
  rw [integral_mul_const, he,sub_zero, ← mul_assoc _ (13*M)] at hb
  exact hb


theorem diffN_update (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (hh : 0 < h)
    (hn : n = 1 ∨ n = 2)
    (hM : ∀ r ∈ Ioo 0 t, |amplitude hε hη q r| ≤ M)
    (hk : ∀ r ∈ Ioo 0 t, diffSize h n (evolveD hε hη q r) ≤ K) :
    Bound₂ (diffN h n (fun x => density (evolveD hε hη q t) x -
      sweep (kernel ε t) (density q) x)) (nonlinearCost ε M t * K) := by
  refine (diffN_drift hε hη q ht hh hn hM hk).congr (diffN_congr ?_ _ _)
  filter_upwards [evolveN_ae hε hη q ht] with x hx
  rw [← hx]
  unfold evolveN profile
  exact (add_sub_cancel_left _ _).symm

theorem diffSize_update (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (hh : 0 < h)
    (hn : n = 1 ∨ n = 2)
    (hM : ∀ r ∈ Ioo 0 t, |amplitude hε hη q r| ≤ M)
    (hk : ∀ r ∈ Ioo 0 t, diffSize h n (evolveD hε hη q r) ≤ K) {B : ℝ}
    (hb : Bound₂ (diffN h n (sweep (kernel ε t) (density q))) B) :
    diffSize h n (evolveD hε hη q t) ≤ B + nonlinearCost ε M t * K := by
  have he := diffN_update hε hη q ht hh hn hM hk
  rw [diffN_sub] at he
  exact (hb.add he |>.congr (g := diffN h n (density (evolveD hε hη q t)))
    (Eventually.of_forall fun x => add_sub_cancel _ _)).2

theorem density_difference₂ (q p : D d) :
    Bound₂ (fun x => density q x - density p x) (√(dist q p)) := by
  rw [← one_mul (dist q p)]
  refine Bound₂.l1 (difference_integrable q p) ?_ ?_
  · filter_upwards [data_range q,data_range p] with x hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  simp_rw [difference_eq]
  rw [Subtype.dist_eq,ambient_dist, ← l1_dist]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem density_ref₂ {q : D d} (hM : ‖q.val‖ ≤ M) :
    Bound₂ (fun x => density q x - ref x) (√(M+‖refExcess‖)) := by
  have hi := (l1_integrable _).congr (ref_sub_ae q)
  rw [← one_mul (M+‖refExcess‖)]
  refine Bound₂.l1 hi ?_ ?_
  · filter_upwards [data_range q] with x hx
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,(ref_bounds x).1,(ref_bounds x).2]
  rw [← l1_norm_congr (ref_sub_ae q)]
  exact (norm_sub_le _ _).trans (add_le_add ((ambient_fst_le q.val).trans hM) le_rfl)

theorem diffSize_le (q p : D d) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    diffSize h n q ≤ diffSize h n p + 2^n*√(dist q p) := by
  have hi := (density_difference₂ q p).diffN h n
  rw [diffN_sub] at hi
  exact ((diffSize_bound hh hn p).add hi |>.congr (g := diffN h n (density q))
    (Eventually.of_forall fun _ => add_sub_cancel _ _)).2

theorem diffSize_cont (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    Continuous (diffSize (d := d) h n) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun p => 2^n * √(dist p q)) (𝓝 q) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 q)).dist tendsto_const_nhds
      (b := q)).sqrt.const_mul (2^n)
  refine squeeze_zero (fun p => dist_nonneg) (fun p => ?_) he
  rw [Real.dist_eq,abs_le]
  have h₁ := diffSize_le p q hh hn
  have h₂ := diffSize_le q p hh hn
  rw [dist_comm q] at h₂
  constructor <;> linarith


theorem nonlinearCost_nn (hε : 0 < ε) (hM : 0 ≤ M) (t : ℝ) :
    0 ≤ nonlinearCost ε M t := by
  have := heatCost_pos hε
  unfold nonlinearCost
  positivity

theorem nonlinearCost_mono (hε : 0 < ε) (hM : 0 ≤ M) (hst : s ≤ t) :
    nonlinearCost ε M s ≤ nonlinearCost ε M t := by
  have := heatCost_pos hε
  unfold nonlinearCost
  gcongr

theorem short_nonlinearCost (ε M : ℝ) (hs : 0 < s) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ s ∧ nonlinearCost ε M τ ≤ 1/4 := by
  obtain ⟨τ,hτ,hτ',hc⟩ := short_sqrt (4*heatCost ε*(13*M)) hs
  exact ⟨τ,hτ,hτ',by unfold nonlinearCost; linarith⟩

theorem diffSize_short (hε : 0 < ε) (hη : 0 < η) (q : D d) (_ht : 0 < t)
    (hh : 0 < h) (hn : n = 1 ∨ n = 2) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Ioo 0 t, |amplitude hε hη q r| ≤ M)
    (hc : nonlinearCost ε M t ≤ 1/2) :
    ∀ r ∈ Ioc 0 t, diffSize h n (evolveD hε hη q r) ≤ 2 * diffSize h n q := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((diffSize_cont hh hn).comp_continuousOn
      ((evolveD_mild hε hη q).2.1.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)))
  refine sup_absorb (B := B) ?_ ?_ (diffSize_nn _ _ _)
  · intro r hr
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hB _ (Ioc_subset_Icc_self hr))
  intro K hK hk r hr
  have hb : Bound₂ (diffN h n (sweep (kernel ε r) (density q))) (diffSize h n q) := by
    have hl : ∀ᵐ x, |density q x| ≤ 1 := (data_range q).mono fun x hx =>
      (abs_of_nonneg hx.1).le.trans hx.2
    rw [diffN_sweep (heat_int hε hr.1) (density_measurable q) hl]
    exact (diffSize_bound hh hn q).heat (diffN_meas (density_measurable q) h n) hε hr.1
  refine (diffSize_update hε hη q hr.1 hh hn
    (fun z hz => hm z (Ioo_subset_Ioo_right hr.2 hz))
    (fun z hz => hk z ⟨hz.1,hz.2.le.trans hr.2⟩) hb).trans (add_le_add le_rfl ?_)
  linarith [mul_le_mul_of_nonneg_right ((nonlinearCost_mono hε hM hr.2).trans hc) hK]

end PeriodicFronts
