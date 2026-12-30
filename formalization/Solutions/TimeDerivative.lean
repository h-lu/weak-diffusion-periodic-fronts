module
public import Solutions.TwoDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering the classical time derivative from the integral evolution

The spatial generator and the differentiated flux are both Gaussian averages
over a shrinking time interval. Estimates with variable starting point give
both time derivatives, including the left one.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε η d t s x : ℝ} {u : ST} {A : ℝ → ℝ}

theorem deriv_from_increments {f : ℝ → ℝ} {g : ℝ × ℝ × ℝ → ℝ} (ht : 0 < t)
    (hg : ContinuousAt g (t,0,0))
    (hi : ∀ s h : ℝ, 0 < s → 0 < h → IntegrableOn (fun r => g (s,h,r)) (Ioo 0 h))
    (he : ∀ s h : ℝ, 0 < s → 0 < h → f (s+h) - f s = ∫ r in Ioo 0 h, g (s,h,r)) :
    HasDerivAt f (g (t,0,0)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨ρ,hρ,hr⟩ := Metric.continuousAt_iff.mp hg (δ/2) (half_pos hδ)
  have hv : ∀ s h : ℝ, 0 < s → 0 < h → |s-t| < ρ → h < ρ →
      dist (slope f s (s+h)) (g (t,0,0)) < δ := by
    intro s h hs hh hs' hh'
    let G := fun r => g (s,h,r) - g (t,0,0)
    have h₁ : ‖∫ r in Ioo 0 h, G r‖ ≤ δ/2 * h := by
      have h₂ : ∀ r ∈ Ioo 0 h, ‖G r‖ ≤ δ/2 := by
        intro r hr'
        unfold G
        rw [← dist_eq_norm]
        refine (hr (x := (s,h,r)) ?_).le
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hh, abs_of_pos hr'.1]
        exact max_lt_iff.mpr ⟨hs',max_lt_iff.mpr ⟨hh',hr'.2.trans hh'⟩⟩
      simpa only [volume_real_Ioo, sub_zero, max_eq_left hh.le] using
        norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top (μ := volume)) h₂
    unfold G at h₁
    rw [Real.norm_eq_abs, integral_sub (hi s h hs hh)
      (integrableOn_const measure_Ioo_lt_top.ne), ← he s h hs hh, setIntegral_const,
      volume_real_Ioo, sub_zero, max_eq_left hh.le, smul_eq_mul] at h₁
    rw [Real.dist_eq,slope_def_field,add_sub_cancel_left,div_sub' hh.ne',
      abs_div, abs_of_pos hh]
    exact ((div_le_iff₀ hh).mpr h₁).trans_lt (half_lt_self hδ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hρ)] with y hy hy' hy''
  rw [Metric.mem_ball,Real.dist_eq] at hy''
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hy) with h|h
  · rw [slope_comm]
    simpa only [add_sub_cancel] using hv y (t-y) hy' (sub_pos.mpr h) hy''
      ((by rw [← neg_sub]; exact (neg_le_abs _).trans_lt hy'') : t-y < ρ)
  simpa only [add_sub_cancel] using hv t (y-t) ht (sub_pos.mpr h)
    (by simpa) ((le_abs_self _).trans_lt hy'')

theorem OnStrips.average_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {S H X : α → ℝ} {a : ℝ} (h : OnStrips u) (hε : 0 < ε) (hs : 0 < s)
    (hS : Tendsto S l (𝓝 s)) (hH : Tendsto H l (𝓝 a)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => average ε (u (S i)) (H i) (X i)) l (𝓝 (average ε (u s) a x)) := by
  obtain ⟨M,_,hb⟩ := h.bounded (s/2) (s+1) (half_pos hs)
  have he := hS.eventually (Icc_mem_nhds (half_lt_self hs) (show s < s+1 by linarith))
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i z => kernel ε 1 z * u (S i) (X i-H i*z))
    (f := fun z => kernel ε 1 z * u s (x-a*z))
    (fun z => |kernel ε 1 z| * M) ?_ ?_ ((heat_int hε one_pos).abs.mul_const M) ?_
  · filter_upwards [he] with i hi
    exact (bounded_product (heat_int hε one_pos) (h.space ((half_pos hs).trans_le hi.1))
      (hb _ hi) _ _).1
  · filter_upwards [he] with i hi
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hi _) (abs_nonneg _)
  exact Eventually.of_forall fun z => (h.tendsto hs hS
    (hX.sub (hH.mul_const z))).const_mul (kernel ε 1 z)


def pdeRate (ε : ℝ) (A : ℝ → ℝ) (u : ST) : ST :=
  fun t x => A t * ((1-2*u t x)*spatialD u t x) + ε * spatialD (spatialD u) t x

theorem SpatialRegular.pdeRate_cont (hu : SpatialRegular u) (ε : ℝ)
    (hA : ContinuousOn A (Ioi 0)) :
    ContinuousOn (Function.uncurry (pdeRate ε A u)) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
  (fluxD_strips hA hu.zero hu.one).cont.add (continuousOn_const.mul hu.two.cont)

theorem Restarts.classical_of_flux {v w : ST} (he : Restarts ε u v) (hε : 0 < ε)
    (hu : SpatialRegular u) (hv : OnStrips v) (hw : OnStrips w)
    (hd : SpatialDeriv v w) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => u s x) (w t x + ε * spatialD (spatialD u) t x) t := by
  let j := spatialD (spatialD u)
  have hj : OnStrips j := hu.two
  let g := fun p : ℝ × ℝ × ℝ =>
    average ε (w (p.1+p.2.2)) (√(p.2.1-p.2.2)) x +
      ε * average ε (j p.1) (√(p.2.1-p.2.2)) x
  have hg : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → 0 < p.1+p.2.2 → ContinuousAt g p := by
    intro p hp hp'
    have h₁ := continuous_fst.tendsto p
    have h₂ := (continuous_fst.comp continuous_snd).tendsto p
    have h₃ := (continuous_snd.comp continuous_snd).tendsto p
    have h₄ := (h₂.sub h₃).sqrt
    exact (hw.average_limit hε hp' (h₁.add h₃) h₄ tendsto_const_nhds).add
      ((hj.average_limit hε hp h₁ h₄ tendsto_const_nhds).const_mul ε)
  have hr : w t x + ε * spatialD (spatialD u) t x = g (t,0,0) := by
    simp only [g,j,add_zero, sub_zero, sqrt_zero, average_zero hε]
  rw [hr]
  refine deriv_from_increments ht (hg _ ht (by simpa)) ?_ ?_
  · intro s a hs ha
    have hc : ContinuousOn (fun r => g (s,a,r)) (Icc 0 a) :=
      fun r hr => ((hg (s,a,r) hs (add_pos_of_pos_of_nonneg hs hr.1)).comp
        (f := fun r => (s,a,r)) (by fun_prop : ContinuousAt (fun r => (s,a,r)) r)).continuousWithinAt
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  intro s a hs ha
  obtain ⟨C,_,hc⟩ := hu.zero.uniform hs
  obtain ⟨D,_,hdx⟩ := hu.one.uniform hs
  obtain ⟨H,_,hxx⟩ := hu.two.uniform hs
  have he₁ := heat_generator_integral hε ha (hu.dx s hs) (hu.dxx s hs)
    (hu.two.space hs) hc hdx hxx x
  have hi : IntegrableOn (fun r => ε * sweep (kernel ε (a-r)) (j s) x) (Ioo 0 a) := by
    have hc' := (continuous_const (y := ε)).mul ((continuous_average hε
      (hj.space hs) hxx x).comp ((continuous_const (y := a)).sub continuous_id').sqrt)
    exact (hc'.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun _ hr => congrArg (ε * ·) (average_eq hε (sub_pos.mpr hr.2) _ _)) measurableSet_Ioo
  change u (s+a) x - u s x = _
  rw [he s a hs ha x, add_comm, add_sub_assoc, ← he₁, response,
    ← integral_add (response_int hε hv hs ha.le x) hi]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  obtain ⟨C',_,hc'⟩ := hv.uniform (add_pos hs hr.1)
  obtain ⟨D',_,hD'⟩ := hw.uniform (add_pos hs hr.1)
  have h := sub_pos.mpr hr.2
  simp only [g,average_eq hε h]
  rw [heat_deriv_comm hε h (hd _ (add_pos hs hr.1)) (hw.space (add_pos hs hr.1)) hc' hD']

theorem Restarts.classical (he : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : SpatialRegular u) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => u s x) (pdeRate ε A u t x) t := by
  exact he.classical_of_flux hε hu (flux_strips hA hu.zero) (fluxD_strips hA hu.zero hu.one)
    (flux_deriv A hu.dx) ht x

theorem evolveN_time (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => evolveN hε hη q s x)
      (pdeRate ε (amplitude hε hη q) (evolveN hε hη q) t x) t :=
  (evolveN_restarts hε hη q).classical hε ((amplitude_cont hε hη q).mono Ioi_subset_Ici_self)
    (evolveN_regular hε hη q) ht x

end PeriodicFronts
