module
public import Solutions.PhysicalFlow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat convolution on bounded continuous functions

In particular these estimates apply to the density itself, whose right tail
is not integrable. Spatial derivatives can be placed on either factor.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε a C D : ℝ} {k l f g : ℝ → ℝ}

theorem sweep_bdd_int (hk : Integrable k) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    (x : ℝ) : Integrable (fun y => k (x-y) * f y) :=
  (hk.comp_sub_left x).mul_bdd (c := C) hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)

theorem sweep_bdd (hk : Integrable k) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    (x : ℝ) : |sweep k f x| ≤ (∫ y, |k y|) * C :=
  sweep_pointwise hk hf.aestronglyMeasurable (Eventually.of_forall hb) x

theorem sweep_flip (k f : ℝ → ℝ) (x : ℝ) : sweep k f x = ∫ z, k z * f (x-z) := by
  rw [sweep_comm, sweep]
  simp_rw [mul_comm (f _)]

theorem sweep_fixed_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {X : α → ℝ} {x : ℝ} (hk : Integrable k)
    (hf : ∀ᶠ i in l, Continuous (F i) ∧ ∀ z, |F i z| ≤ C)
    (hv : ∀ z, Tendsto (fun i => F i (X i-z)) l (𝓝 (f (x-z)))) :
    Tendsto (fun i => sweep k (F i) (X i)) l (𝓝 (sweep k f x)) := by
  simp_rw [sweep_flip]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |k z| * C)
    ?_ ?_ (hk.abs.mul_const C)
    (Eventually.of_forall fun z => (hv z).const_mul (k z))
  · filter_upwards [hf] with i hi
    exact hk.1.mul (hi.1.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
  filter_upwards [hf] with i hi
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_mul]
                                         exact mul_le_mul_of_nonneg_left (hi.2 _) (abs_nonneg _)

theorem sweep_bdd_cont (hk : Integrable k) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C) :
    Continuous (sweep k f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact sweep_fixed_limit (F := fun _ => f) (X := id) hk
    (Eventually.of_forall fun _ => ⟨hf,hb⟩) (fun z => (hf.tendsto _).comp (tendsto_id.sub_const z))

theorem sweep_variation (hk : Integrable k) (hl : Integrable l)
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ C) (x : ℝ) :
    |sweep k f x - sweep l f x| ≤ (∫ z, |k z-l z|)*C := by
  have h := sweep_bdd (hk.sub hl) hf hb x
  simpa only [sweep,Pi.sub_apply,sub_mul,integral_sub (sweep_bdd_int hk hf hb _)
    (sweep_bdd_int hl hf hb _)] using h

theorem sweep_bdd_limit {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {F K : α → ℝ → ℝ} {X : α → ℝ} {x : ℝ} (hk : Integrable k)
    (hK : ∀ᶠ i in L, Integrable (K i))
    (hK' : Tendsto (fun i => ∫ z, |K i z-k z|) L (𝓝 0))
    (hf : ∀ᶠ i in L, Continuous (F i) ∧ ∀ z, |F i z| ≤ C)
    (hv : ∀ z, Tendsto (fun i => F i (X i-z)) L (𝓝 (f (x-z)))) :
    Tendsto (fun i => sweep (K i) (F i) (X i)) L (𝓝 (sweep k f x)) := by
  have he : Tendsto (fun i => sweep (K i) (F i) (X i) - sweep k (F i) (X i)) L (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun i => (∫ z, |K i z-k z|)*C) ?_ (by simpa using hK'.mul_const C)
    filter_upwards [hK,hf] with i hi hi'
    rw [Real.norm_eq_abs]
    exact sweep_variation hi hk hi'.1 hi'.2 _
  simpa only [sub_add_cancel, zero_add] using he.add (sweep_fixed_limit hk hf hv)

theorem sweep_deriv_right (hk : Integrable k) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : Continuous g) (hb : ∀ z, |f z| ≤ C) (hd : ∀ z, |g z| ≤ D) (x : ℝ) :
    HasDerivAt (sweep k f) (sweep k g x) x := by
  have hc := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  rw [show sweep k f = fun x => ∫ z, k z * f (x-z) from funext (sweep_flip _ _),
    sweep_flip]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v z => k z * f (v-z)) (F' := fun v z => k z * g (v-z))
    (x₀ := x) (bound := fun z => |k z| * D) univ_mem (Eventually.of_forall fun v => ?_)
    ?_ ?_ ?_ (hk.abs.mul_const _) ?_).2
  · exact hk.1.mul (hc.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
  · simpa only [one_mul] using bounded_product hk hc hb 1 x
  · exact hk.1.mul (hg.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
  · exact Eventually.of_forall fun z v _ => by rw [Real.norm_eq_abs,abs_mul]
                                               exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)
  exact Eventually.of_forall fun z v _ => ((hf _).comp_sub_const v z).const_mul _


theorem sweep_ftc_le (hk : Integrable k) (hl : Integrable l) (hl' : Continuous l)
    (h : ∀ z, HasDerivAt k (l z) z) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    {x y : ℝ} (hxy : x ≤ y) :
    ∫ z in x..y, sweep l f z = sweep k f y - sweep k f x := by
  have hm : Continuous (Function.uncurry fun z r => l (z-r)) :=
    hl'.comp (continuous_fst.sub continuous_snd)
  have hi : Integrable (Function.uncurry fun z r => l (z-r))
      ((volume.restrict (Ioc x y)).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun z => hl.comp_sub_left z, ?_⟩
    simp only [Function.uncurry, integral_sub_left_eq_self (fun r => ‖l r‖)]
    exact integrableOn_const measure_Ioc_lt_top.ne
  have hj : Integrable (Function.uncurry fun z r => l (z-r) * f r)
      ((volume.restrict (Ioc x y)).prod volume) :=
    hi.mul_bdd (c := C) (hf.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
  rw [intervalIntegral.integral_of_le hxy]
  unfold sweep
  rw [integral_integral_swap hj, ← integral_sub (sweep_bdd_int hk hf hb y)
    (sweep_bdd_int hk hf hb x)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hxy, ← sub_mul]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => k (z-r)) (fun z _ => (h _).comp_sub_const z r)
    ((hl'.comp (continuous_id'.sub continuous_const)).intervalIntegrable _ _)

theorem sweep_deriv_left (hk : Integrable k) (hl : Integrable l) (hl' : Continuous l)
    (h : ∀ z, HasDerivAt k (l z) z) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    (x : ℝ) : HasDerivAt (sweep k f) (sweep l f x) x := by
  have hc := sweep_bdd_cont hl hf hb
  have he : (fun y => sweep k f x + ∫ z in x..y, sweep l f z) = sweep k f := by
    funext y
    rcases le_total x y with hxy|hyx
    · rw [sweep_ftc_le hk hl hl' h hf hb hxy, add_sub_cancel]
    rw [intervalIntegral.integral_symm, sweep_ftc_le hk hl hl' h hf hb hyx]
    ring
  rw [← he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem heat_deriv (hε : 0 < ε) (ha : 0 < a) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ C) (x : ℝ) :
    HasDerivAt (sweep (kernel ε a) f) (sweep (kernelX ε a) f x) x :=
  sweep_deriv_left (heat_int hε ha) (heatX_int hε ha) (heatX_cont ε a)
    (gaussian_slope ε a) hf hb x

theorem heat_deriv_comm (hε : 0 < ε) (ha : 0 < a) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : Continuous g) (hb : ∀ z, |f z| ≤ C) (hd : ∀ z, |g z| ≤ D) :
    sweep (kernelX ε a) f = sweep (kernel ε a) g :=
  funext fun x => (heat_deriv hε ha (continuous_iff_continuousAt.mpr
    fun y => (hf y).continuousAt) hb x).unique (sweep_deriv_right (heat_int hε ha) hf hg hb hd x)


theorem sweep_bdd_assoc (hk : Integrable k) (hl : Integrable l)
    (hk' : Continuous k) (hl' : Continuous l) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C) :
    sweep k (sweep l f) = sweep (sweep k l) f := by
  funext x
  have hc : Continuous (Function.uncurry fun r z => k (x-r) * l (r-z)) :=
    (hk'.comp (continuous_const.sub continuous_fst)).mul
      (hl'.comp (continuous_fst.sub continuous_snd))
  have hi : Integrable (Function.uncurry fun r z => k (x-r) * l (r-z)) (volume.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun r => (hl.comp_sub_left r).const_mul (k (x-r)), ?_⟩
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, integral_const_mul,
      integral_sub_left_eq_self (fun r => |l r|)]
    exact (hk.comp_sub_left x).abs.mul_const _
  have hj : Integrable (Function.uncurry fun r z => k (x-r) * (l (r-z) * f z))
      (volume.prod volume) := by
    simp only [← mul_assoc]
    exact hi.mul_bdd (c := C) (hf.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
  unfold sweep
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  simp_rw [← mul_assoc, integral_mul_const]
  congr 1
  rw [← integral_sub_right_eq_self (fun y => k (x-z-y)*l y) z]
  simp only [sub_sub_sub_cancel_right]

theorem heatX_bdd (hε : 0 < ε) (ha : 0 < a) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    (x : ℝ) : |sweep (kernelX ε a) f x| ≤ heatCost ε / √a * C := by
  simpa only [heatX_norm hε ha] using sweep_bdd (heatX_int hε ha) hf hb x

theorem heat_bdd (hε : 0 < ε) (ha : 0 < a) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    (x : ℝ) : |sweep (kernel ε a) f x| ≤ C := by
  simpa only [heat_norm hε ha, one_mul] using sweep_bdd (heat_int hε ha) hf hb x

def twiceHeat (ε a : ℝ) (f : ℝ → ℝ) :=
  sweep (kernelX ε (a/2)) (sweep (kernelX ε (a/2)) f)

theorem heatX_deriv (hε : 0 < ε) (ha : 0 < a) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ C) (x : ℝ) :
    HasDerivAt (sweep (kernelX ε a) f) (twiceHeat ε a f x) x := by
  have h := half_pos ha
  have hd := heat_deriv hε h (sweep_bdd_cont (heatX_int hε h) hf hb)
    (heatX_bdd hε h hf hb) x
  rwa [sweep_bdd_assoc (heat_int hε h) (heatX_int hε h) (heat_cont ε _)
    (heatX_cont ε _) hf hb, heat_sweep_heatX hε h h, add_halves] at hd

end PeriodicFronts
