module
public import Solutions.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The drift is of smaller order than time off the physical range

If the mobility vanishes near a point, the derivative kernel pays its full
Gaussian tail there. The argument is local in space and in backward time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε η M ρ t T x : ℝ} {q : Ambient} {Q : ℝ → Ambient}

theorem heat_off_zero (hε : 0 < ε) (hρ : 0 < ρ) :
    Tendsto (fun t => kernel ε t ρ) (𝓝[>] 0) (𝓝 0) := by
  let C := 4*ε / (ρ^2*√(4*π*ε))
  have hc : Tendsto (fun t => C * √t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto.sqrt.const_mul C
  refine squeeze_zero' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heat_pos hε ht _).le) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h := Real.add_one_le_exp (ρ^2 / (4*ε*t))
  have he : (exp (ρ^2 / (4*ε*t)))⁻¹ ≤ (ρ^2 / (4*ε*t))⁻¹ :=
    by rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [kernel, neg_div, exp_neg, sqrt_mul (by positivity)]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans (le_of_eq ?_)
  unfold C
  field_simp
  rw [sq_sqrt ht'.le]

theorem local_sweep (hε : 0 < ε) (ht : 0 < t) (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hm : AEStronglyMeasurable u volume) (hb : ∀ᵐ y, |u y| ≤ M)
    (hz : ∀ᵐ y, |x-y| ≤ ρ → u y = 0) :
    |sweep (kernelX ε t) u x| ≤ 2 * kernel ε t ρ * M := by
  let f := (Iic (-ρ)).indicator (kernelX ε t)
  let g := (Ioi ρ).indicator (kernelX ε t)
  have hf : Integrable f := (heatX_int hε ht).indicator measurableSet_Iic
  have hg : Integrable g := (heatX_int hε ht).indicator measurableSet_Ioi
  have he : sweep (kernelX ε t) u x = sweep (f+g) u x := by
    refine integral_congr_ae ?_
    filter_upwards [hz] with y hy
    by_cases hl : x-y ≤ -ρ
    · have hn : ¬ρ < x-y := by linarith
      simp [f,g,hl,hn]
    by_cases hr : ρ < x-y
    · simp [f,g,hl,hr]
    simp only [hy (abs_le.mpr ⟨le_of_not_ge hl,le_of_not_gt hr⟩),mul_zero]
  have h₁ : (∫ z, |f z|) = kernel ε t ρ := by
    simp only [f, ← Real.norm_eq_abs, norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_Iic]
    simp only [Real.norm_eq_abs]
    rw [← heat_sym ε t ρ, ← heatX_half hε ht]
    refine setIntegral_congr_fun measurableSet_Iic fun z hz => abs_of_nonneg ?_
    exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      ((mem_Iic.mp hz).trans (neg_nonpos.mpr hρ.le)) (by positivity))) (heat_pos hε ht z).le
  have h₂ : (∫ z, |g z|) = kernel ε t ρ := by
    have he' : (∫ z in Ioi ρ, |kernelX ε t z|) = -(∫ z in Ioi ρ, kernelX ε t z) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => abs_of_nonpos ?_
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (div_nonneg (hρ.trans hz).le (by positivity))) (heat_pos hε ht _).le
    simp only [g, ← Real.norm_eq_abs, norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_Ioi]
    simp only [Real.norm_eq_abs, he', heatX_tail hε ht, neg_neg]
  have h₃ : 0 ≤ M := by
    obtain ⟨y,hy⟩ := hb.exists
    exact (abs_nonneg _).trans hy
  rw [he]
  refine (sweep_pointwise (hf.add hg) hm hb x).trans (mul_le_mul_of_nonneg_right ?_ h₃)
  have hh := integral_mono (hf.add hg).abs (hf.abs.add hg.abs)
    (fun z => abs_add_le (f z) (g z))
  simpa only [Pi.add_apply, integral_add hf.abs hg.abs, h₁, h₂, two_mul] using hh


theorem HeatSegment.quiet (h : HeatSegment ε q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) (hv : profile ε q Q t x ∉ Icc (0 : ℝ) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ Ioc 0 T, |s-t| ≤ ρ →
      ∀ᵐ y : ℝ, |x-y| ≤ ρ → advect (Q s) y = 0 := by
  have he := (profile_cont hε h.1 q (t,x) ⟨ht,mem_univ _⟩).tendsto.eventually
    (isClosed_Icc.isOpen_compl.eventually_mem hv)
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨R/2, half_pos hR, ?_⟩
  intro s hs hst
  filter_upwards [h.profile_flux hε hs] with y hy
  intro hxy
  have hp : profile ε q Q s y ∉ Icc (0 : ℝ) 1 := by
    refine hr (a := (s,y)) ⟨?_, hs, mem_univ _⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm y]
    exact max_lt_iff.mpr ⟨hst.trans_lt (half_lt_self hR), hxy.trans_lt (half_lt_self hR)⟩
  rw [hy, mobility_zero, mul_zero]
  exact or_iff_not_imp_left.mpr fun hh =>
    le_of_not_ge fun hh' => hp ⟨(lt_of_not_ge hh).le, hh'⟩

theorem HeatSegment.drift_small (h : HeatSegment ε q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) (hv : profile ε q Q t x ∉ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), |drift ε (fun r => Q (t-a+r)) a x| ≤ a*δ := by
  obtain ⟨ρ,hρ,hr⟩ := h.quiet hε ht hv
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
  have hl : Tendsto (fun a => 2 * kernel ε a ρ * (7*C/4)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((heat_off_zero hε hρ).const_mul 2).mul_const (7*C/4)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhdsWithin_iff.mp (hl.eventually (gt_mem_nhds hδ))
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht.1 (lt_min hρ hd))] with a ha
  have ha₀ := ha.1
  obtain ⟨hat, haρ, had⟩ := (and_congr_right fun _ => lt_min_iff).mp (lt_min_iff.mp ha.2)
  have hm : MapsTo (fun r => t-a+r) (Icc 0 a) (Icc 0 T) :=
    fun r h' => ⟨by linarith [h'.1], by linarith [h'.2,ht.2]⟩
  have hi := signal_int hε ha₀.le
    (h.1.comp (continuousOn_const.add continuousOn_id) hm) x
  have he : (∫ _ : ℝ in Ioo 0 a, δ) = a*δ := by
    rw [setIntegral_const, volume_real_Ioo, sub_zero, max_eq_left ha₀.le, smul_eq_mul]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs
    (integrableOn_const measure_Ioo_lt_top.ne) ?_).trans he.le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r h'
  have hs := hm (Ioo_subset_Icc_self h')
  have he : t-a+r ∈ Ioc 0 T := ⟨by linarith [h'.1], hs.2⟩
  have hz := hr _ he (abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩)
  have hb : ∀ᵐ y, |advect (Q (t-a+r)) y| ≤ 7*C/4 := by
    filter_upwards [advect_bound (Q (t-a+r))] with y hy
    rw [F, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at hy
    exact hy.trans (by have := (ambient_snd_le _).trans (hC _ hs)
                       gcongr)
  have ha' := sub_pos.mpr h'.2
  refine (local_sweep hε ha' hρ (l1_integrable _).1 hb hz).trans ?_
  refine le_of_lt (hd' (a := a-r) ⟨?_, ha'⟩)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha']
  linarith [h'.1]

theorem OnSegment.quiet (h : OnSegment ε η q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) (hv : profile ε q Q t x ∉ Icc (0 : ℝ) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ Ioc 0 T, |s-t| ≤ ρ →
      ∀ᵐ y : ℝ, |x-y| ≤ ρ → advect (Q s) y = 0 :=
  h.heat.quiet hε ht hv

theorem OnSegment.drift_small (h : OnSegment ε η q Q T) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) (hv : profile ε q Q t x ∉ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), |drift ε (fun r => Q (t-a+r)) a x| ≤ a*δ :=
  h.heat.drift_small hε ht hv hδ

end PeriodicFronts
