module
public import Solutions.WellPosed
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A contact argument for one-dimensional parabolic equations

Only local spatial differentiability is needed at a positive maximum.
The final time may itself be the contact time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {a b t x ε p q : ℝ} {f g : ℝ → ℝ} {u v : ST}

theorem spatial_max_sign (hm : IsLocalMax f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (he : HasDerivAt g q x) :
    g x = 0 ∧ q ≤ 0 := by
  have hx := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨hx,?_⟩
  by_contra! hq
  have h₀ := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp
    (he.hasDerivWithinAt (s := Ioi x))
  have h₁ : ∀ᶠ y in 𝓝[>] x, 0 < g y := by
    filter_upwards [self_mem_nhdsWithin,h₀.eventually_const_lt hq] with y hy hy'
    rw [slope_def_field,hx,sub_zero] at hy'
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp hy'
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hd
  have hm' : ∀ᶠ y in 𝓝 x, f y ≤ f x := hm
  have hev : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b ∧ y ∈ Metric.ball x δ ∧ f y ≤ f x := by
    filter_upwards [Ioo_mem_nhdsGT (show x < b from hb), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x hδ),hm'.filter_mono nhdsWithin_le_nhds] with y hy hy' hy''
    exact ⟨hy,hy',hy''⟩
  obtain ⟨y,hy,hy',hy''⟩ := hev.exists
  have hi : ∀ z ∈ Icc x y, HasDerivAt f (g z) z := by
    intro z hz
    apply h
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)] at hy'
    linarith [hz.2]
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g hy.1
    (fun z hz => (hi z hz).continuousAt.continuousWithinAt)
    (fun z hz => hi z (Ioo_subset_Icc_self hz))
  have hp : 0 < g z := hb' ⟨hz.1,hz.2.trans hy.2⟩
  rw [hz'] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy'')
    (sub_nonneg.mpr hy.1.le))

/-- At (t,x), u has time derivative p, local spatial derivative g and
second spatial derivative q. -/
structure ContactDerivatives (u : ST) (t x p : ℝ) (g : ℝ → ℝ) (q : ℝ) : Prop where
  time : HasDerivAt (fun r => u r x) p t
  space : ∀ᶠ y in 𝓝 x, HasDerivAt (u t) (g y) y
  slope : HasDerivAt g q x

theorem ContactDerivatives.sub {r s : ℝ} (hu : ContactDerivatives u t x p f q)
    (hv : ContactDerivatives v t x r g s) :
    ContactDerivatives (fun z w => u z w - v z w) t x (p-r) (fun y => f y - g y) (q-s) :=
  ⟨hu.time.fun_sub hv.time,(hu.space.and hv.space).mono fun _ h => h.1.fun_sub h.2,
    hu.slope.fun_sub hv.slope⟩

theorem ContactDerivatives.neg (hu : ContactDerivatives u t x p g q) :
    ContactDerivatives (fun z w => -u z w) t x (-p) (fun y => -g y) (-q) :=
  ⟨hu.time.neg,hu.space.mono fun _ h => h.neg,hu.slope.neg⟩

/-- A strict differential inequality at positive points rules out a
positive maximum. Spatial compactness is needed only at positive points. -/
theorem parabolic_contact (hε : 0 < ε)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (h₀ : ∀ x, u a x ≤ 0)
    (hk : ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x, 0 < u t x → |x| ≤ R)
    (hd : ∀ t ∈ Ioc a b, ∀ x, 0 < u t x →
      ∃ (p : ℝ) (g : ℝ → ℝ) (q B : ℝ),
        ContactDerivatives u t x p g q ∧ p < ε*q + B*g x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ 0 := by
  intro s hs y
  by_contra! h
  obtain ⟨R,hR⟩ := hk
  have hy : (s,y) ∈ Icc a b ×ˢ Icc (-R) R := ⟨hs,abs_le.mp (hR _ hs y h)⟩
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,hy⟩
      (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have hp : 0 < u t x := h.trans_le (hm hy)
  have ht' : a < t := ht.1.lt_of_ne (by rintro rfl; exact hp.not_ge (h₀ _))
  have hv : ∀ r ∈ Icc a b, ∀ z, u r z ≤ u t x := by
    intro r hr z
    rcases le_or_gt (u r z) 0 with hz|hz
    · exact hz.trans hp.le
    exact hm (show (r,z) ∈ Icc a b ×ˢ Icc (-R) R from ⟨hr,abs_le.mp (hR _ hr _ hz)⟩)
  obtain ⟨p,g,q,B,he,hl⟩ := hd t ⟨ht',ht.2⟩ x hp
  obtain ⟨hx,hq⟩ := spatial_max_sign (f := u t) (Eventually.of_forall (hv t ht))
    he.space he.slope
  have hw := deriv_left_sign ht' he.time.hasDerivWithinAt
    (fun r hr => hv r (Icc_subset_Icc_right ht.2 hr) x)
  rw [hx,mul_zero,add_zero] at hl
  exact hl.not_ge ((mul_nonpos_of_nonneg_of_nonpos hε.le hq).trans hw)

end PeriodicFronts
