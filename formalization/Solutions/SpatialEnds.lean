module
public import Solutions.TimeDerivative
public import Solutions.Sigmoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# End limits of the positive-time solution

Lipschitz control converts L¹ tails to pointwise tails. The analogous
estimate for the first derivative follows from the mean value theorem.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t L : ℝ} {f g : ℝ → ℝ}

theorem heat_lip_error (hε : 0 < ε) (ht : 0 < t)
    (hi : Integrable f) (hf : ∀ x y, |f y - f x| ≤ L * |y-x|) (x : ℝ) :
    |sweep (kernel ε t) f x - f x| ≤ L * (2*ε*heatCost ε * √t) := by
  have hk := heat_int hε ht
  have hv : Integrable (fun z => |z| * kernel ε t z) := by
    simpa only [abs_mul,abs_of_pos (heat_pos hε ht _)] using (heat_moment_int hε ht).abs
  have he : (∫ z, f x * kernel ε t z) = f x := by
    rw [integral_const_mul,heat_mass hε ht,mul_one]
  have hu := (hi.comp_sub_left x).mul_bdd hk.1 (c := 1 / √(4*π*ε*t))
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact heat_upper hε ht _)
  rw [sweep_comm, sweep, ← he, ← integral_sub hu (hk.const_mul _),
    ← heat_first_moment hε ht, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hu.sub (hk.const_mul _)).abs (hv.const_mul _) ?_)
  intro z
  simp only [← sub_mul, abs_mul, abs_of_pos (heat_pos hε ht _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa using hf x (x-z)) (heat_pos hε ht _).le

theorem integrable_lip_tail (hi : Integrable f) (hf : ∀ x y, |f y - f x| ≤ L * |y-x|) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hc : Continuous (fun t => L * (2*1*heatCost 1 * √t)) := by fun_prop
  obtain ⟨t,ht,h⟩ := (Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const
      (show L * (2*1*heatCost 1 * √0) < δ/2 by simpa using half_pos hδ))).exists
  obtain ⟨S,hS,hs⟩ := heat_compact_tail one_pos ht (isCompact_singleton
    (x := hi.toL1 f)) (half_pos hδ)
  filter_upwards [mem_cocompact.mpr ⟨S,hS,subset_rfl⟩] with x hx
  have he := hs x hx _ (mem_singleton _)
  rw [sweep_congr (EventuallyEq.refl _ _) hi.coeFn_toL1] at he
  rw [Real.dist_eq,sub_zero]
  have hu := (heat_lip_error one_pos ht hi hf x).trans_lt h
  have hh := abs_sub (sweep (kernel 1 t) f x) (sweep (kernel 1 t) f x - f x)
  rw [sub_sub_cancel] at hh
  linarith


theorem ends_of_density {q : D d} (he : f =ᵐ[volume] density q)
    (hf : ∀ x y, |f y - f x| ≤ L * |y-x|) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 1) := by
  have hl : ∀ x y, |(f y - ref y) - (f x - ref x)| ≤ (L+1/2) * |y-x| := by
    intro x y
    rw [sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hf x y) (slope_bound hasDeriv_ref refD_abs x y))
  have hi := (l1_integrable _).congr ((ref_sub_ae q).trans (he.symm.sub (EventuallyEq.refl _ ref)))
  have hh := integrable_lip_tail hi hl
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at hh
  have hn : sigmoid 2 0 = ref := by ext; norm_num [sigmoid]
  have h₀ := sigmoid_left (by norm_num : (0 : ℝ) < 2) 0
  have h₁ := sigmoid_right (by norm_num : (0 : ℝ) < 2) 0
  rw [hn] at h₀ h₁
  exact ⟨by simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hh.1.add h₀,
    by simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hh.2.add h₁⟩

theorem evolveN_ends (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    Tendsto (evolveN hε hη q t) atBot (𝓝 0) ∧ Tendsto (evolveN hε hη q t) atTop (𝓝 1) := by
  have h := evolveN_regular hε hη q
  obtain ⟨C,_,hc⟩ := h.one.uniform ht
  exact ends_of_density (evolveN_ae hε hη q ht) (slope_bound (h.dx t ht) hc)

theorem slope_at_end {l : Filter ℝ} {a : ℝ}
    (hl : ∀ h : ℝ, Tendsto (fun x => x+h) l l)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x y, |g y - g x| ≤ L * |y-x|)
    (he : Tendsto f l (𝓝 a)) : Tendsto g l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨h,hh,h'⟩ := (Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h)
    (((continuous_const (y := L)).mul continuous_id').continuousWithinAt.tendsto
      (x := 0) |>.eventually_lt_const (show L * (0:ℝ) < δ/2 by simpa using half_pos hδ))).exists
  have hv : Tendsto (fun x => (f (x+h) - f x) / h) l (𝓝 0) := by
    simpa using ((he.comp (hl h)).sub he).div_const h
  filter_upwards [hv.abs.eventually_lt_const (show |(0 : ℝ)| < δ/2 by
    simpa using half_pos hδ)] with x hx
  have hc := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope f g (show x < x+h by linarith)
    hc.continuousOn (fun z _ => hf z)
  rw [add_sub_cancel_left] at hy'
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hg 0 1)
  have h₁ : |g y - g x| < δ/2 := (hg x y).trans_lt
    ((mul_le_mul_of_nonneg_left (by rw [abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2] :
      |y-x| ≤ h) hL).trans_lt h')
  rw [Real.dist_eq, sub_zero]
  have h₂ := abs_sub (g y) (g y - g x)
  rw [sub_sub_cancel] at h₂
  change |(f (x+h) - f x) / h| < δ/2 at hx
  rw [← hy'] at hx
  linarith

theorem evolveN_slope_ends (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    Tendsto (deriv (evolveN hε hη q t)) atBot (𝓝 0) ∧
    Tendsto (deriv (evolveN hε hη q t)) atTop (𝓝 0) := by
  have he := evolveN_ends hε hη q ht
  have h := evolveN_regular hε hη q
  obtain ⟨C,_,hc⟩ := h.two.uniform ht
  have hh := slope_bound (h.dxx t ht) hc
  exact ⟨slope_at_end (fun a => tendsto_atBot_add_const_right _ a tendsto_id) (h.dx t ht) hh he.1,
    slope_at_end (fun a => tendsto_atTop_add_const_right _ a tendsto_id) (h.dx t ht) hh he.2⟩

end PeriodicFronts
