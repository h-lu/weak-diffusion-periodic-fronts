module
public import Solutions.WeakSlides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Sobolev norm read from whole-line differences

For an arbitrary weak jet the difference quotients converge strongly in
L². This permits estimates for the X metric directly in terms of
translated increments, including at the nonsmooth initial time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d h r C : ℝ} {f g p q : ℝ → ℝ}

def translationGap (g : ℝ → ℝ) (z : ℝ) := size₂ (fun x => g (x-z) - g x)

theorem continuous_translationGap (hg : MemLp g 2 volume) : Continuous (translationGap g) := by
  have he : translationGap g = fun z => dist (shiftLp (hg.toLp g) z) (hg.toLp g) := by
    funext z
    refine (l2_dist_version ((shiftLp_ae (hg.toLp g) z).trans ?_) hg.coeFn_toLp).symm
    exact (measurePreserving_sub_right volume z).quasiMeasurePreserving.tendsto_ae.eventually
      hg.coeFn_toLp
  rw [he]
  exact (continuous_shiftLp (by simp) _).dist continuous_const

@[simp] theorem translationGap_zero (g : ℝ → ℝ) : translationGap g 0 = 0 := by
  simp [translationGap,size₂]

theorem translationGap_le (hg : MemLp g 2 volume) (z : ℝ) :
    translationGap g z ≤ size₂ g + size₂ g := by
  have hb : Bound₂ g (size₂ g) := ⟨hg,le_rfl⟩
  exact ((hb.comp (measurePreserving_sub_right volume z)).sub hb).2

theorem slide_close (hg : MemLp g 2 volume) (hm : Measurable g) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Bound₂ (fun x => slide h g x - h*g x) (r*h) := by
  have hc := (continuous_translationGap hg).comp continuous_neg
  have he : ∀ᶠ z in 𝓝 (0 : ℝ), translationGap g (-z) < r :=
    (hc.tendsto 0).eventually_lt_const (by simpa using hr)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have ht : (∫ _ : ℝ in Ioc 0 h, r) = r*h := by
    rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hh.1.le, smul_eq_mul, mul_comm]
  have hb := bound₂_integral (μ := volume.restrict (Ioc 0 h))
    (F := fun z x => g (x+z) - g x) (w := fun _ => r)
    (((hm.comp (measurable_snd.add measurable_fst)).sub
      (hm.comp measurable_snd)).aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      refine ⟨(Bound₂.inc ⟨hg,le_rfl⟩ z).1, ?_⟩
      have hz' : dist z 0 < δ := by simpa [abs_of_pos hz.1] using hz.2.trans_lt hh.2
      simpa only [translationGap,sub_neg_eq_add] using (hd hz').le)
  rw [ht] at hb
  refine hb.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_sub (slide_int h hg x) (integrableOn_const (C := g x) measure_Ioc_lt_top.ne),
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hh.1.le,smul_eq_mul,slide]

def StrongDifference (n : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ h in 𝓝[>] (0 : ℝ),
    Bound₂ (fun x => diffN h n f x - h^n*g x) (r*h^n)

theorem SlideDerivative.strong (hf : SlideDerivative f g) : StrongDifference 1 f g := by
  intro r hr
  filter_upwards [self_mem_nhdsWithin, slide_close hf.mem hf.meas hr] with h hh he
  rw [pow_one]
  exact he.congr ((hf.eq h hh).symm.sub (EventuallyEq.refl _ _))

theorem SlideDerivative.strong_two (hf : SlideDerivative f g) (hg : SlideDerivative g q) :
    StrongDifference 2 f q := by
  intro r hr
  filter_upwards [self_mem_nhdsWithin, slide_close hg.mem hg.meas (half_pos hr),
    hg.strong _ (half_pos hr)] with h hh he hd
  have hh' : 0 < h := hh
  rw [diffN_one,pow_one] at hd
  have h₀ := slide_bound hh' ((inc_meas hf.meas h).sub (measurable_const.mul hg.meas)) hd
  have h₁ := h₀.add (he.scale h)
  rw [abs_of_pos hh', show (r/2*h)*h+h*(r/2*h) = r*h^2 by ring] at h₁
  refine h₁.congr ?_
  filter_upwards [hf.double_eq hh'] with x hx
  simp only [hx,slide, Pi.sub_apply, Pi.mul_apply]
  rw [integral_sub (slide_int h (hg.inc_bound hh').1 x)
    ((slide_int h hg.mem x).const_mul h), integral_const_mul]
  ring

theorem StrongDifference.le {n : ℕ} (he : StrongDifference n f g)
    (hb : ∀ h : ℝ, 0 < h → Bound₂ (diffN h n f) (C*h^n)) :
    size₂ g ≤ C := by
  refine le_of_forall_pos_le_add fun r hr => ?_
  obtain ⟨h,hh,hd⟩ := (Eventually.and (self_mem_nhdsWithin :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h) (he r hr)).exists
  have hs := ((hb h hh).sub hd).congr (g := fun x => h^n * g x)
    (Eventually.of_forall fun _ => sub_sub_cancel _ _)
  have hu := hs.2
  rw [size₂_scale, abs_of_pos (by positivity), ← add_mul,mul_comm] at hu
  exact le_of_mul_le_mul_right hu (by positivity)

theorem SlideDerivative.shift (hf : SlideDerivative f g) (z : ℝ) :
    SlideDerivative (fun x => f (x-z)) (fun x => g (x-z)) := by
  refine ⟨hf.meas.comp (measurable_id.sub measurable_const),
    hf.mem.comp_measurePreserving (measurePreserving_sub_right volume z), fun h hh => ?_⟩
  filter_upwards [(measurePreserving_sub_right volume z).quasiMeasurePreserving.tendsto_ae.eventually
    (hf.eq h hh)] with x hx
  simpa only [inc,slide, add_sub_right_comm x _ z] using hx

end PeriodicFronts
