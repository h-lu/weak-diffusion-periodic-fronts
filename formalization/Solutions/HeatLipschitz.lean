module
public import Solutions.BoundedSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial estimates at positive lag

The second differentiated convolution is defined by splitting the heat time
in half. On Lipschitz inputs it only costs one singular kernel factor.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology NNReal
set_option autoImplicit false
variable {ε a C D L : ℝ} {k f g : ℝ → ℝ}

theorem slope_bound (hf : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, |g x| ≤ C) (x y : ℝ) :
    |f y - f x| ≤ C * |y-x| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := g) (fun z _ => (hf z).hasDerivWithinAt)
    (C := C) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z) (mem_univ x) (mem_univ y)

theorem derivative_bound (hL : 0 ≤ L) (hf : ∀ x y, |f y - f x| ≤ L * |y-x|)
    {x v : ℝ} (hv : HasDerivAt f v x) : |v| ≤ L := by
  have hh : LipschitzWith ⟨L,hL⟩ f := LipschitzWith.of_dist_le_mul fun y x => by
    rw [Real.dist_eq,Real.dist_eq]
    exact hf x y
  rw [← Real.norm_eq_abs]
  exact hv.le_of_lipschitz hh

theorem heat_spatial_lip (hε : 0 < ε) (ha : 0 < a) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ C) (x y : ℝ) :
    |sweep (kernel ε a) f y - sweep (kernel ε a) f x| ≤ heatCost ε / √a * C * |y-x| :=
  slope_bound (heat_deriv hε ha hf hb) (heatX_bdd hε ha hf hb) x y

theorem sweep_increment (hk : Integrable k) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ C) {x y : ℝ} (hd : ∀ z, |f (y-z) - f (x-z)| ≤ D) :
    |sweep k f y - sweep k f x| ≤ (∫ z, |k z|) * D := by
  have hi : ∀ x, Integrable (fun z => k z * f (x-z)) :=
    fun x => by simpa only [one_mul] using bounded_product hk hf hb 1 x
  rw [sweep_flip, sweep_flip, ← integral_sub (hi y) (hi x), ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hi y).sub (hi x)).abs (hk.abs.mul_const _) fun z => ?_)
  change |k z*f (y-z) - k z*f (x-z)| ≤ |k z| * D
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hd z) (abs_nonneg _)

theorem twiceHeat_bound (hε : 0 < ε) (ha : 0 < a) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ C) (hL : 0 ≤ L) (hd : ∀ x y, |f y - f x| ≤ L * |y-x|) (x : ℝ) :
    |twiceHeat ε a f x| ≤ heatCost ε / √a * L := by
  have := heatCost_pos hε
  refine derivative_bound (by positivity) ?_ (heatX_deriv hε ha hf hb x)
  intro x y
  have hh := sweep_increment (heatX_int hε ha) hf hb (x := x) (y := y)
    (D := L * |y-x|) (fun z => by simpa using hd (x-z) (y-z))
  rwa [heatX_norm hε ha, ← mul_assoc] at hh

theorem heatX_bdd_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {A X : α → ℝ} {x : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hA : Tendsto A l (𝓝 a)) (hf : ∀ᶠ i in l, Continuous (F i) ∧ ∀ z, |F i z| ≤ C)
    (hv : ∀ z, Tendsto (fun i => F i (X i-z)) l (𝓝 (f (x-z)))) :
    Tendsto (fun i => sweep (kernelX ε (A i)) (F i) (X i)) l (𝓝 (sweep (kernelX ε a) f x)) := by
  have hg := hA.eventually_const_lt ha
  refine sweep_bdd_limit (heatX_int hε ha) (hg.mono fun i hi => heatX_int hε hi) ?_ hf hv
  refine (tendsto_iff_dist_tendsto_zero.mp ((heatXL_cont hε ha).tendsto.comp hA)).congr' ?_
  filter_upwards [hg] with i hi
  exact l1_dist_congr (heatXL_ae hε hi) (heatXL_ae hε ha)

theorem twiceHeat_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {A X : α → ℝ} {x : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hA : Tendsto A l (𝓝 a)) (hf : ∀ᶠ i in l, Continuous (F i) ∧ ∀ z, |F i z| ≤ C)
    (hv : ∀ z, Tendsto (fun i => F i (X i-z)) l (𝓝 (f (x-z)))) :
    Tendsto (fun i => twiceHeat ε (A i) (F i) (X i)) l (𝓝 (twiceHeat ε a f x)) := by
  have h := half_pos ha
  have hu := hA.div_const 2
  refine heatX_bdd_limit (C := heatCost ε / √(a/4) * C) hε h hu ?_ ?_
  · filter_upwards [hf, hu.eventually_const_lt (show a/4 < a/2 by linarith)] with i hi hi'
    have hp := lt_trans (by positivity : 0 < a/4) hi'
    refine ⟨sweep_bdd_cont (heatX_int hε hp) hi.1 hi.2, fun z =>
      (heatX_bdd hε hp hi.1 hi.2 z).trans ?_⟩
    have hC := (abs_nonneg _).trans (hi.2 0)
    have := heatCost_pos hε
    gcongr
  · intro z
    refine heatX_bdd_limit hε h hu hf ?_
    intro y
    simpa only [sub_sub] using hv (z+y)

end PeriodicFronts
