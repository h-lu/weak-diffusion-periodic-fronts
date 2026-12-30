module
public import Solutions.SpatialLip
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One spatial derivative on the interior of a parabolic strip

Bound the derivative of the time integral by a single square-root singularity,
using the increment estimate. The resulting derivative has a jointly continuous
version at every positive time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε a b s t x : ℝ} {u v : ST}

def responseD (ε : ℝ) (v : ST) (s t x : ℝ) :=
  ∫ r in Ioo 0 t, twiceHeat ε (t-r) (v (s+r)) x

theorem twice_integrand_meas (hε : 0 < ε) (hv : OnStrips v) (hs : 0 < s) (t x : ℝ) :
    AEStronglyMeasurable (fun r => twiceHeat ε (t-r) (v (s+r)) x)
      (volume.restrict (Ioo 0 t)) := by
  have hc : ContinuousOn (fun r => twiceHeat ε (t-r) (v (s+r)) x) (Ioo 0 t) :=
    fun r hr => hv.twice_limit hε (sub_pos.mpr hr.2) (add_pos hs hr.1)
      (continuousWithinAt_id.tendsto.const_sub t) (continuousWithinAt_id.tendsto.const_add s)
      tendsto_const_nhds
  exact hc.aestronglyMeasurable measurableSet_Ioo

theorem response_deriv (hε : 0 < ε) (hv : OnStrips v) (hl : SpatialLip v)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (response ε v s t) (responseD ε v s t x) x := by
  obtain ⟨C,_,hc⟩ := hv.bounded s (s+t) hs
  obtain ⟨L,hL,h⟩ := hl s (s+t) hs
  have hr : ∀ r ∈ Ioo 0 t, s+r ∈ Icc s (s+t) :=
    fun r hr => ⟨le_add_of_nonneg_right hr.1.le, add_le_add_right hr.2.le _⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 t))
    (F := fun x r => sweep (kernelX ε (t-r)) (v (s+r)) x)
    (F' := fun x r => twiceHeat ε (t-r) (v (s+r)) x)
    (x₀ := x) (bound := fun r => heatCost ε / √(t-r)*L) univ_mem
    (Eventually.of_forall fun y => (response_int hε hv hs ht.le y).aestronglyMeasurable)
    (response_int hε hv hs ht.le x) (twice_integrand_meas hε hv hs _ _) ?_
    ((singular_scaled ht.le _).1.mul_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
    intro y _
    rw [Real.norm_eq_abs]
    exact twiceHeat_bound hε (sub_pos.mpr hr'.2) (hv.space (add_pos hs hr'.1))
      (hc _ (hr r hr')) hL (h _ (hr r hr')) y
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
    exact fun y _ => heatX_deriv hε (sub_pos.mpr hr'.2) (hv.space (add_pos hs hr'.1))
      (hc _ (hr r hr')) y

theorem responseD_lag (ht : 0 ≤ t) (ε : ℝ) (v : ST) (s x : ℝ) :
    responseD ε v s t x = ∫ a in Ioo 0 t, twiceHeat ε a (v (s+(t-a))) x := by
  rw [← reverse_time ht (fun a => twiceHeat ε a (v (s+(t-a))) x)]
  simp only [responseD, sub_sub_cancel]

theorem responseD_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A X : α → ℝ} (hε : 0 < ε) (hv : OnStrips v) (hl : SpatialLip v)
    (hs : 0 < s) (ht : 0 < t) (hA : Tendsto A l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => responseD ε v s (A i) (X i)) l (𝓝 (responseD ε v s t x)) := by
  let T := t+1
  have ht' : t < T := by unfold T; linarith
  obtain ⟨C,_,hc⟩ := hv.bounded s (s+T) hs
  obtain ⟨L,hL,h⟩ := hl s (s+T) hs
  have hp := heatCost_pos hε
  have he := hA.eventually (Ioo_mem_nhds ht ht')
  have hb : ∀ r ∈ Ioo 0 T, ∀ a ∈ Ioo 0 r, s+(r-a) ∈ Icc s (s+T) :=
    fun r hr a ha => ⟨le_add_of_nonneg_right (sub_nonneg.mpr ha.2.le),
      add_le_add_right ((sub_le_self _ ha.1.le).trans hr.2.le) _⟩
  rw [responseD_lag ht.le]
  refine Tendsto.congr' (he.mono fun i h => (responseD_lag h.1.le ε v s (X i)).symm)
    (lag_limit (K := fun i a => twiceHeat ε a (v (s+(A i-a))) (X i))
      ht'.le hA (he.mono fun i h => h.2.le) ?_
      ((root_int (ht.trans ht').le (heatCost ε)).1.mul_const L) (by intros; positivity) ?_ ?_)
  · filter_upwards [he] with i hi
    have hv' : ContinuousOn (fun a => twiceHeat ε a (v (s+(A i-a))) (X i)) (Ioo 0 (A i)) :=
      fun a ha => hv.twice_limit hε ha.1 (hs.trans_le (hb _ hi _ ha).1)
        continuousWithinAt_id ((continuousWithinAt_id.tendsto.const_sub (A i)).const_add s)
        tendsto_const_nhds
    exact hv'.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [he] with i hi
    intro a ha
    rw [Real.norm_eq_abs]
    have h' := hb _ hi _ ha
    exact twiceHeat_bound hε ha.1 (hv.space (hs.trans_le h'.1)) (hc _ h') hL (h _ h') _
  · intro a ha
    exact hv.twice_limit hε ha.1 (add_pos hs (sub_pos.mpr ha.2)) tendsto_const_nhds
      ((hA.sub_const a).const_add s) hX


theorem Restarts.gradient (he : Restarts ε u v) (hε : 0 < ε)
    (hu : OnStrips u) (hv : OnStrips v) (hl : SpatialLip v)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (u (s+t))
      (sweep (kernelX ε t) (u s) x + responseD ε v s t x) x := by
  obtain ⟨C,_,hh⟩ := hu.uniform hs
  rw [show u (s+t) = fun x => sweep (kernel ε t) (u s) x + response ε v s t x
    from funext (he s t hs ht)]
  exact (heat_deriv hε ht (hu.space hs) hh x).add (response_deriv hε hv hl hs ht x)

theorem Restarts.smooth (he : Restarts ε u v) (hε : 0 < ε)
    (hu : OnStrips u) (hv : OnStrips v) (hi : FluxIncrements u v) :
    OnStrips (spatialD u) ∧ ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (u t) (spatialD u t x) x := by
  have hl := he.spatialLip hε hu hv hi
  have hvl := hi.spatialLip hl
  have hf : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (u t) (spatialD u t x) x := by
    intro t ht x
    have h := he.gradient hε hu hv hvl (half_pos ht) (half_pos ht) x
    rw [add_halves] at h
    exact h.differentiableAt.hasDerivAt
  refine ⟨⟨?_,?_⟩,hf⟩
  · rintro ⟨t,x⟩ hp
    have ht : 0 < t := hp.1
    have hs := half_pos ht
    have hh := half_lt_self ht
    have eq : ∀ p : ℝ × ℝ, t/2 < p.1 → spatialD u p.1 p.2 =
        sweep (kernelX ε (p.1-t/2)) (u (t/2)) p.2 + responseD ε v (t/2) (p.1-t/2) p.2 := by
      intro p hh'
      have hd := (he.gradient hε hu hv hvl hs (sub_pos.mpr hh') p.2).deriv
      rwa [add_sub_cancel] at hd
    apply ContinuousAt.continuousWithinAt
    have hA : Tendsto (fun p : ℝ × ℝ => p.1-t/2) (𝓝 (t,x)) (𝓝 (t-t/2)) :=
      (continuous_fst.tendsto _).sub_const _
    have hX : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (t,x)) (𝓝 x) := continuous_snd.tendsto _
    unfold ContinuousAt
    rw [Function.uncurry_apply_pair, eq (t,x) hh]
    refine ((hu.heatX_limit hε (sub_pos.mpr hh) hs hA tendsto_const_nhds hX).add
      (responseD_limit hε hv hvl hs (sub_pos.mpr hh) hA hX)).congr' ?_
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually_const_lt hh] with p hp'
    exact (eq p hp').symm
  · intro a b ha
    obtain ⟨L,hL,h⟩ := hl a b ha
    exact ⟨L,hL,fun t ht x => derivative_bound hL (h t ht) (hf _ (ha.trans_le ht.1) x)⟩

end PeriodicFronts
