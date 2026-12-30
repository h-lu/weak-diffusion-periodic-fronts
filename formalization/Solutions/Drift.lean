module
public import Solutions.HeatAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The drift integral and a continuous positive-time representative

The time supremum estimate uses the bounded mobility even on signed states.
For joint continuity the input of the convolution need only vary in L¹.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε η M a t s T x : ℝ} {q : Ambient} {Q : ℝ → Ambient}

def signal (ε a : ℝ) (q : Ambient) (x : ℝ) := sweep (kernelX ε a) (advect q) x

def drift (ε : ℝ) (Q : ℝ → Ambient) (t x : ℝ) := ∫ r in Ioo 0 t, signal ε (t-r) (Q r) x

theorem signal_bound (hε : 0 < ε) (ha : 0 < a) (hq : |q.snd| ≤ M) (x : ℝ) :
    |signal ε a q x| ≤ heatCost ε / √a * (7*M/4) := by
  have hb := sweep_pointwise (heatX_int hε ha) (l1_integrable (advect q)).1 (advect_bound q) x
  rw [heatX_norm hε ha, F, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at hb
  have := heatCost_pos hε
  refine hb.trans ?_
  gcongr

theorem signal_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A X : α → ℝ} {P : α → Ambient} (hε : 0 < ε) (ha : 0 < a)
    (hA : Tendsto A l (𝓝 a)) (hP : Tendsto P l (𝓝 q)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => signal ε (A i) (P i) (X i)) l (𝓝 (signal ε a q x)) :=
  heatX_sweep_limit hε ha hA ((continuous_advect.tendsto _).comp hP) hX

theorem signal_int (hε : 0 < ε) (ht : 0 ≤ t) (hc : ContinuousOn Q (Icc 0 t)) (x : ℝ) :
    IntegrableOn (fun r => signal ε (t-r) (Q r) x) (Ioo 0 t) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have he : ContinuousOn (fun r => signal ε (t-r) (Q r) x) (Ioo 0 t) :=
    fun r hr => signal_tendsto hε (sub_pos.mpr hr.2)
      (continuousWithinAt_id.tendsto.const_sub t) ((hc.mono Ioo_subset_Icc_self) r hr)
      tendsto_const_nhds
  refine ((singular_scaled ht (heatCost ε)).1.mul_const (7*M/4)).mono'
    (he.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact signal_bound hε (sub_pos.mpr hr.2)
    ((ambient_snd_le _).trans (hM r (Ioo_subset_Icc_self hr))) x

theorem drift_bound (hε : 0 < ε) (ht : 0 ≤ t) (hc : ContinuousOn Q (Icc 0 t))
    (hM : ∀ r ∈ Icc 0 t, |(Q r).snd| ≤ M) (x : ℝ) :
    |drift ε Q t x| ≤ (heatCost ε * (2 * √t)) * (7*M/4) := by
  obtain ⟨hi,he⟩ := singular_scaled ht (heatCost ε)
  rw [sub_zero] at he
  unfold drift
  rw [← he, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (signal_int hε ht hc x).abs (hi.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact signal_bound hε (sub_pos.mpr hr.2) (hM r (Ioo_subset_Icc_self hr)) x

theorem drift_lag (ht : 0 ≤ t) (ε : ℝ) (Q : ℝ → Ambient) (x : ℝ) :
    drift ε Q t x = ∫ a in Ioo 0 t, signal ε a (Q (t-a)) x := by
  rw [← reverse_time ht (fun a => signal ε a (Q (t-a)) x)]
  simp only [drift, sub_sub_cancel]

theorem drift_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A X : α → ℝ} (hε : 0 < ε) (hc : ContinuousOn Q (Icc 0 T))
    (ht : t ∈ Icc 0 T) (hu : ∀ᶠ i in l, A i ∈ Icc 0 T)
    (hA : Tendsto A l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => drift ε Q (A i) (X i)) l (𝓝 (drift ε Q t x)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm := (norm_nonneg _).trans (hM t ht)
  have hp := heatCost_pos hε
  have hi := (root_int (ht.1.trans ht.2) (heatCost ε)).1.mul_const (7*M/4)
  have hv : ∀ r ∈ Icc 0 T, ∀ s ∈ Ioo 0 r, r-s ∈ Icc 0 T :=
    fun r hr s hs => ⟨sub_nonneg.mpr hs.2.le, (sub_le_self _ hs.1.le).trans hr.2⟩
  rw [drift_lag ht.1]
  refine Tendsto.congr' (hu.mono fun i h => (drift_lag h.1 ε Q (X i)).symm)
    (lag_limit (K := fun i a => signal ε a (Q (A i-a)) (X i))
      ht.2 hA (hu.mono fun _ h => h.2) ?_ hi (by intros; positivity) ?_ ?_)
  · filter_upwards [hu] with i H
    have hh := hc.comp (continuousOn_const.sub continuousOn_id) (hv _ H)
    have h : ContinuousOn (fun a => signal ε a (Q (A i-a)) (X i)) (Ioo 0 (A i)) :=
      fun s hs => signal_tendsto hε hs.1 continuousWithinAt_id (hh s hs) tendsto_const_nhds
    exact h.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hu] with i H
    intro s hs
    rw [Real.norm_eq_abs]
    exact signal_bound hε hs.1 ((ambient_snd_le _).trans (hM _ (hv _ H _ hs))) _
  · intro s hs
    refine signal_tendsto hε hs.1 tendsto_const_nhds
      ((hc _ (hv _ ht _ hs)).tendsto.comp (f := fun i => A i-s)
        (tendsto_nhdsWithin_iff.mpr ⟨hA.sub_const s, ?_⟩)) hX
    filter_upwards [hu, hA.eventually_const_lt hs.2] with i H hi
    exact hv _ H s ⟨hs.1, hi⟩

end PeriodicFronts
