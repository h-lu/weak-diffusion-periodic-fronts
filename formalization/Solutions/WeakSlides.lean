module
public import Solutions.DerivativeL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Translations of the weak derivatives in the frozen Sobolev graph

An identity with moving test functions identifies the increments of the
given a.e. representative. No representative with pointwise smoothness
at the initial time is required.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {h C : ℝ} {u v : L2} {f g : ℝ → ℝ}

/-- Unnormalized integral of translates over a positive increment. -/
def slide (h : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ z in Ioc 0 h, g (x+z)

theorem slide_int (h : ℝ) (hg : MemLp g 2 volume) (x : ℝ) :
    IntegrableOn (fun z => g (x+z)) (Ioc 0 h) := by
  have ht := hg.comp_measurePreserving (measurePreserving_add_left volume x)
  exact ((ht.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_Icc (a := 0) (b := h))).mono_set Ioc_subset_Icc_self

theorem slide_bound (hh : 0 < h) (hm : Measurable g) (hg : Bound₂ g C) :
    Bound₂ (slide h g) (C*h) := by
  have ht : (∫ _ : ℝ in Ioc 0 h, C) = C*h := by
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le, smul_eq_mul, mul_comm]
  rw [← ht]
  exact bound₂_integral (F := fun z x => g (x+z))
    (hm.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable
    (integrableOn_const measure_Ioc_lt_top.ne)
    (Eventually.of_forall fun z => hg.translate z)

theorem l2_product_interval (h : ℝ) {G : ST} (hm : Measurable (Function.uncurry G))
    (hf : MemLp f 2 volume) (hg : ∀ z, Bound₂ (G z) C) :
    Integrable (Function.uncurry fun z x => G z x * f x)
      ((volume.restrict (Ioc 0 h)).prod volume) := by
  have hme : AEStronglyMeasurable (Function.uncurry fun z x => G z x * f x)
      ((volume.restrict (Ioc 0 h)).prod volume) :=
    hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff hme).mpr ⟨Eventually.of_forall fun z =>
    (hg z).1.integrable_mul hf, ?_⟩
  refine (integrableOn_const (C := C * size₂ f) measure_Ioc_lt_top.ne).mono'
    hme.norm.integral_prod_right' ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simpa only [Function.uncurry,Real.norm_eq_abs] using (l2_pair_abs (hg z).1 hf).trans
    (mul_le_mul_of_nonneg_right (hg z).2 (size₂_nn f))

theorem test_translation (φ u : ℝ → ℝ) (z : ℝ) :
    (∫ x, φ x * u (x+z)) = ∫ x, φ (x-z) * u x := by
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := volume) (fun x => φ (x-z) * u x) z)

theorem WeakDx.translated_test (hu : WeakDx u v) {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (z : ℝ) :
    (∫ x, v (x+z) * φ x) = -(∫ x, deriv φ (x-z) * u x) := by
  have he : deriv (fun x => φ (x-z)) = fun x => deriv φ (x-z) := by
    funext x
    exact ((hc.differentiable (by simp) (x-z)).hasDerivAt.comp_sub_const x z).deriv
  have hh := hu (fun x => φ (x-z)) (hc.comp (contDiff_id.sub contDiff_const))
    (hk.comp_homeomorph (Homeomorph.subRight z))
  rw [he] at hh
  simp_rw [mul_comm (v (_+z))]
  exact (test_translation φ v z).trans hh

theorem WeakDx.inc_eq (hu : WeakDx u v) (hh : 0 < h) :
    inc h u =ᵐ[volume] slide h v := by
  have h₀ : Bound₂ (u : ℝ → ℝ) (size₂ u) := ⟨Lp.memLp _,le_rfl⟩
  have h₁ : Bound₂ (v : ℝ → ℝ) (size₂ v) := ⟨Lp.memLp _,le_rfl⟩
  have hm := (Lp.stronglyMeasurable v).measurable
  refine ae_eq_of_integral_contDiff_smul_eq
    ((h₀.inc h).1.locallyIntegrable (by norm_num))
    ((slide_bound hh hm h₁).1.locallyIntegrable (by norm_num)) ?_
  intro φ hc hk
  simp only [smul_eq_mul]
  have hp : MemLp φ 2 volume := hc.continuous.memLp_of_hasCompactSupport hk
  have hd := hc.continuous_deriv (by simp)
  have hd' : Bound₂ (deriv φ) (size₂ (deriv φ)) :=
    ⟨hd.memLp_of_hasCompactSupport hk.deriv,le_rfl⟩
  have hi := l2_product_interval h (G := fun z x => v (x+z))
    (hm.comp (measurable_snd.add measurable_fst)) hp h₁.translate
  have hj := l2_product_interval h (G := fun z x => deriv φ (x-z))
    (hd.measurable.comp (measurable_snd.sub measurable_fst)) h₀.1
    (fun z => hd'.comp (measurePreserving_sub_right volume z))
  have he : (∫ x, φ x * slide h v x) =
      -(∫ x, (φ x - φ (x-h)) * u x) := by
    simp only [slide, mul_comm (φ _) (∫ _ in _, _), ← integral_mul_const]
    rw [← integral_integral_swap hi]
    simp_rw [hu.translated_test hc hk, integral_neg]
    rw [integral_integral_swap hj]
    simp_rw [integral_mul_const, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_comp_sub_left (deriv φ), sub_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ =>
        (hc.differentiable (by simp) y).hasDerivAt) (hd.intervalIntegrable _ _)]
  rw [he]
  simp only [inc, mul_sub, sub_mul]
  erw [integral_sub (hp.integrable_mul (h₀.translate h).1) (hp.integrable_mul h₀.1),
    integral_sub (hp.integrable_mul h₀.1)
      ((hp.comp_measurePreserving (measurePreserving_sub_right volume h)).integrable_mul h₀.1)]
  exact (congrArg (· - (∫ x, φ x * u x)) (test_translation φ u h)).trans (neg_sub _ _).symm

/-- The increment identity with a global square-integrable derivative. -/
structure SlideDerivative (f g : ℝ → ℝ) : Prop where
  meas : Measurable g
  mem : MemLp g 2 volume
  eq : ∀ h : ℝ, 0 < h → inc h f =ᵐ[volume] slide h g

theorem WeakDx.slideDerivative (hu : WeakDx u v) : SlideDerivative u v :=
  ⟨(Lp.stronglyMeasurable _).measurable,Lp.memLp _,fun _ hh => hu.inc_eq hh⟩

theorem slideDerivative_of_deriv (hf : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g)
    (hg : MemLp g 2 volume) : SlideDerivative f g := by
  refine ⟨hc.measurable,hg,fun h hh => Eventually.of_forall fun x => ?_⟩
  rw [inc,slide, ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_comp_add_left,
    add_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
      (hc.intervalIntegrable _ _)]

variable {p q : ℝ → ℝ}

theorem SlideDerivative.congr (hf : SlideDerivative f g) (he : f =ᵐ[volume] p) :
    SlideDerivative p g :=
  ⟨hf.meas,hf.mem,fun h hh => (inc_congr he.symm h).trans (hf.eq h hh)⟩

theorem SlideDerivative.add (hf : SlideDerivative f g) (hp : SlideDerivative p q) :
    SlideDerivative (fun x => f x + p x) (fun x => g x + q x) := by
  refine ⟨hf.meas.add hp.meas,hf.mem.add hp.mem,fun h hh => ?_⟩
  rw [← diffN_one, diffN_add, diffN_one, diffN_one]
  refine ((hf.eq h hh).add (hp.eq h hh)).trans (Eventually.of_forall fun x => ?_)
  exact (integral_add (slide_int h hf.mem x) (slide_int h hp.mem x)).symm

theorem SlideDerivative.sub (hf : SlideDerivative f g) (hp : SlideDerivative p q) :
    SlideDerivative (fun x => f x - p x) (fun x => g x - q x) := by
  refine ⟨hf.meas.sub hp.meas,hf.mem.sub hp.mem,fun h hh => ?_⟩
  rw [← diffN_one, diffN_sub, diffN_one, diffN_one]
  refine ((hf.eq h hh).sub (hp.eq h hh)).trans (Eventually.of_forall fun x => ?_)
  exact (integral_sub (slide_int h hf.mem x) (slide_int h hp.mem x)).symm

theorem SlideDerivative.inc_bound (hf : SlideDerivative f g) (hh : 0 < h) :
    Bound₂ (inc h f) (size₂ g * h) :=
  (slide_bound hh hf.meas ⟨hf.mem,le_rfl⟩).congr (hf.eq h hh).symm

theorem SlideDerivative.double_eq (hf : SlideDerivative f g) (hh : 0 < h) :
    diffN h 2 f =ᵐ[volume] slide h (inc h g) := by
  refine (inc_congr (hf.eq h hh) h).trans (Eventually.of_forall fun x => ?_)
  rw [inc, slide, slide, ← integral_sub (slide_int h hf.mem _) (slide_int h hf.mem _)]
  simp only [slide,inc, add_right_comm x h]

theorem SlideDerivative.double_bound (hf : SlideDerivative f g) (hg : SlideDerivative g q)
    (hh : 0 < h) : Bound₂ (diffN h 2 f) (size₂ q * h^2) := by
  rw [sq,← mul_assoc]
  exact (slide_bound hh (inc_meas hf.meas _) (hg.inc_bound hh)).congr (hf.double_eq hh).symm

variable {d : ℝ}

def dxX (x : X d) (z : ℝ) := (jet x).snd.fst z + refD z
def dxxX (x : X d) (z : ℝ) := (jet x).snd.snd z + refDD z

theorem dxX_slide (x : X d) : SlideDerivative (density (base x)) (dxX x) := by
  refine (x.property.2.1.slideDerivative.add
    (slideDerivative_of_deriv hasDeriv_ref refD_cont refD_mem)).congr ?_
  filter_upwards [x.property.1] with z hz
  exact (congrArg (· + ref z) hz).trans (sub_add_cancel _ _)

theorem dxxX_slide (x : X d) : SlideDerivative (dxX x) (dxxX x) :=
  x.property.2.2.slideDerivative.add
    (slideDerivative_of_deriv hasDeriv_refD refDD_cont refDD_mem)

end PeriodicFronts
