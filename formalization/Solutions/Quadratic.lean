module
public import Solutions.Balance
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic estimates for functions and spatial versions

The real L² norm is used only together with a membership proof. Bounds
that must also establish integrability carry it explicitly.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
set_option autoImplicit false
variable {f g : ℝ → ℝ} {C D : ℝ}

def size₂ (f : ℝ → ℝ) := (eLpNorm f 2 volume).toReal

def Bound₂ (f : ℝ → ℝ) (C : ℝ) : Prop := MemLp f 2 volume ∧ size₂ f ≤ C

theorem size₂_nn (f : ℝ → ℝ) : 0 ≤ size₂ f := ENNReal.toReal_nonneg

theorem Bound₂.nn (h : Bound₂ f C) : 0 ≤ C := (size₂_nn f).trans h.2

theorem Bound₂.weaken (h : Bound₂ f C) (he : C ≤ D) : Bound₂ f D := ⟨h.1,h.2.trans he⟩

theorem size₂_congr (he : f =ᵐ[volume] g) : size₂ f = size₂ g :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae he)

theorem Bound₂.congr (h : Bound₂ f C) (he : f =ᵐ[volume] g) : Bound₂ g C :=
  ⟨h.1.ae_eq he,(size₂_congr he).ge.trans h.2⟩

theorem Bound₂.mono (h : Bound₂ g C) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x, |f x| ≤ |g x|) : Bound₂ f C := by
  have he : ∀ᵐ x, ‖f x‖ ≤ ‖g x‖ := by simpa only [Real.norm_eq_abs] using hb
  exact ⟨h.1.mono hf he, (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_mono_ae hf he)).trans h.2⟩

theorem size₂_add (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    size₂ (f+g) ≤ size₂ f + size₂ g := by
  unfold size₂
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

theorem size₂_sub (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    size₂ (f-g) ≤ size₂ f + size₂ g := by
  unfold size₂
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by norm_num))

theorem Bound₂.add (hf : Bound₂ f C) (hg : Bound₂ g D) : Bound₂ (fun x => f x+g x) (C+D) :=
  ⟨hf.1.add hg.1,(size₂_add hf.1 hg.1).trans (add_le_add hf.2 hg.2)⟩

theorem Bound₂.sub (hf : Bound₂ f C) (hg : Bound₂ g D) : Bound₂ (fun x => f x-g x) (C+D) :=
  ⟨hf.1.sub hg.1,(size₂_sub hf.1 hg.1).trans (add_le_add hf.2 hg.2)⟩

theorem size₂_scale (f : ℝ → ℝ) (a : ℝ) : size₂ (fun x => a*f x) = |a| * size₂ f := by
  change (eLpNorm (a • f) 2 volume).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
  rfl

theorem Bound₂.scale (hf : Bound₂ f C) (a : ℝ) : Bound₂ (fun x => a*f x) (|a| * C) :=
  ⟨hf.1.const_mul _, by rw [size₂_scale]; exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _)⟩

theorem Bound₂.abs (hf : Bound₂ f C) : Bound₂ (fun x => |f x|) C :=
  hf.mono hf.1.abs.aestronglyMeasurable (Eventually.of_forall fun _ => (abs_abs _).le)

theorem Bound₂.comp (hf : Bound₂ f C) {φ : ℝ → ℝ} (hφ : MeasurePreserving φ volume volume) :
    Bound₂ (fun x => f (φ x)) C := by
  change Bound₂ (f ∘ φ) C
  exact ⟨hf.1.comp_measurePreserving hφ, by unfold size₂; rw [eLpNorm_comp_measurePreserving hf.1.aestronglyMeasurable hφ]; exact hf.2⟩

theorem Bound₂.translate (hf : Bound₂ f C) (a : ℝ) : Bound₂ (fun x => f (x+a)) C :=
  hf.comp (measurePreserving_add_right volume a)

theorem l2_inner_version (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)

theorem size₂_sq (hf : MemLp f 2 volume) : size₂ f ^ 2 = ∫ x, f x ^ 2 := by
  simp only [sq]
  rw [← l2_inner_version hf hf,real_inner_self_eq_norm_sq,Lp.norm_toLp]
  exact (sq _).symm

theorem l2_pair (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ size₂ f * size₂ g := by
  rw [← l2_inner_version hf hg]
  simpa only [Lp.norm_toLp,size₂] using abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

theorem l2_pair_abs (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, |f x * g x|) ≤ size₂ f * size₂ g := by
  simp_rw [abs_mul]
  exact (le_abs_self _).trans ((l2_pair hf.abs hg.abs).trans (mul_le_mul
    (Bound₂.abs ⟨hf,le_rfl⟩).2 (Bound₂.abs ⟨hg,le_rfl⟩).2 (size₂_nn _) (size₂_nn _)))

theorem Bound₂.limit {F : ℕ → ℝ → ℝ} (h : ∀ i, Bound₂ (F i) C)
    (hf : AEStronglyMeasurable f volume)
    (hl : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))) : Bound₂ f C := by
  have hC := (h 0).nn
  have he : eLpNorm f 2 volume ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => (h i).1.aestronglyMeasurable) f hf hl).trans
      (liminf_le_of_frequently_le (Eventually.frequently ?_))
    exact Eventually.of_forall fun i =>
      (ENNReal.le_ofReal_iff_toReal_le (h i).1.eLpNorm_ne_top hC).mpr (h i).2
  have hh := he.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hh,(ENNReal.le_ofReal_iff_toReal_le hh.ne hC).mp he⟩


/-- Dual estimate without assuming global square integrability of the output.
The bounded test functions obtained by cutting off f recover that assertion. -/
theorem bound₂_of_pair (hC : 0 ≤ C) (hf : AEStronglyMeasurable f volume)
    (h : ∀ g : ℝ → ℝ, MemLp g 2 volume → |∫ x, f x * g x| ≤ C * size₂ g) : Bound₂ f C := by
  let S (i : ℕ) := Icc (-(i : ℝ)) (i : ℝ) ∩ {x | |hf.mk f x| ≤ i}
  have hs : ∀ i, MeasurableSet (S i) := fun i =>
    measurableSet_Icc.inter (measurableSet_le (continuous_abs.measurable.comp hf.measurable_mk) measurable_const)
  let G (i : ℕ) := (S i).indicator f
  have hg : ∀ i, MemLp (G i) 2 volume := by
    intro i
    have hi := memLp_indicator_const (μ := (volume : Measure ℝ)) 2
      (hs i).nullMeasurableSet (i : ℝ)
      (Or.inr ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne)
    refine hi.mono' (hf.indicator (hs i)) ?_
    filter_upwards [hf.ae_eq_mk] with x hx
    by_cases hxi : x ∈ S i
    · simp only [G,indicator_of_mem hxi,Real.norm_eq_abs,hx]
      exact hxi.2
    simp [G,hxi]
  refine Bound₂.limit (F := G) ?_ hf ?_
  · intro i
    refine ⟨hg i, ?_⟩
    have he : (fun x => G i x ^ 2) = fun x => f x * G i x := by
      funext x
      by_cases hx : x ∈ S i <;> simp [G,hx,sq]
    have hh := (le_abs_self _).trans (h _ (hg i))
    rw [← he, ← size₂_sq (hg i)] at hh
    nlinarith [size₂_nn (G i)]
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max |x| |hf.mk f x|))] with i hi
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
    exact (indicator_of_mem (show x ∈ S i from ⟨(abs_le.mp h₁),h₂⟩) f).symm

theorem bound₂_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F : α → ℝ → ℝ} {w : α → ℝ} (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume))
    (hw : Integrable w μ) (h : ∀ᵐ a ∂μ, Bound₂ (F a) (w a)) :
    Bound₂ (fun x => ∫ a, F a x ∂μ) (∫ a, w a ∂μ) := by
  refine bound₂_of_pair (integral_nonneg_of_ae (h.mono fun a ha => ha.nn))
    (hm.comp_quasiMeasurePreserving (Measure.measurePreserving_swap.quasiMeasurePreserving)).integral_prod_right' ?_
  intro g hg
  have hme : AEStronglyMeasurable
      (Function.uncurry fun a x => F a x * g x) (μ.prod volume) :=
    hm.mul hg.aestronglyMeasurable.comp_snd
  have hb : ∀ᵐ a ∂μ, (∫ x, |F a x * g x|) ≤ w a * size₂ g := by
    filter_upwards [h] with a ha
    exact (l2_pair_abs ha.1 hg).trans (mul_le_mul_of_nonneg_right ha.2 (size₂_nn g))
  have hi : Integrable (Function.uncurry fun a x => F a x * g x) (μ.prod volume) := by
    refine (integrable_prod_iff hme).mpr
      ⟨h.mono fun a ha => ha.1.integrable_mul hg, ?_⟩
    refine (hw.mul_const (size₂ g)).mono' hme.norm.integral_prod_right' ?_
    filter_upwards [hb] with a ha
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simpa only [Function.uncurry,Real.norm_eq_abs] using ha
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hi]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hi.integral_prod_left.abs
    (hw.mul_const _) (hb.mono fun _ ha => abs_integral_le_integral_abs.trans ha))


theorem Bound₂.sweep {k : ℝ → ℝ} (hf : Bound₂ f C)
    (hm : Measurable f) (hk : Integrable k) :
    Bound₂ (PeriodicFronts.sweep k f) ((∫ z, |k z|) * C) := by
  rw [show PeriodicFronts.sweep k f = fun x => ∫ z, k z * f (x-z) from
    funext (sweep_flip _ _), ← integral_mul_const]
  refine bound₂_integral (F := fun z x => k z * f (x-z)) ?_ (hk.abs.mul_const C) ?_
  · exact hk.1.comp_fst.mul
      ((hm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable)
  exact Eventually.of_forall fun z => (hf.comp (measurePreserving_sub_right volume z)).scale _

theorem Bound₂.heat {ε t : ℝ} (hf : Bound₂ f C) (hm : Measurable f)
    (hε : 0 < ε) (ht : 0 < t) : Bound₂ (PeriodicFronts.sweep (kernel ε t) f) C := by
  simpa only [heat_norm hε ht,one_mul] using hf.sweep hm (heat_int hε ht)

theorem Bound₂.heatX {ε t : ℝ} (hf : Bound₂ f C) (hm : Measurable f)
    (hε : 0 < ε) (ht : 0 < t) :
    Bound₂ (PeriodicFronts.sweep (kernelX ε t) f) (heatCost ε / √t * C) := by
  simpa only [heatX_norm hε ht] using hf.sweep hm (heatX_int hε ht)

theorem Bound₂.l1 {f : ℝ → ℝ} (hi : Integrable f) (hb : ∀ᵐ x, |f x| ≤ C)
    (hd : (∫ x, |f x|) ≤ D) : Bound₂ f (√(C*D)) := by
  have hC : 0 ≤ C := by obtain ⟨x,hx⟩ := hb.exists; exact (abs_nonneg _).trans hx
  have hl : ∀ᵐ x, f x ^ 2 ≤ C * |f x| := hb.mono fun x hx => by
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))
  have hf : Integrable (fun x => f x ^ 2) :=
    (hi.abs.const_mul C).mono' (hi.1.pow 2) (hl.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hx)
  have hm := (memLp_two_iff_integrable_sq hi.1).mpr hf
  refine ⟨hm,Real.le_sqrt_of_sq_le ?_⟩
  rw [size₂_sq hm]
  exact (integral_mono_ae hf (hi.abs.const_mul C) hl).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hd hC)

theorem size₂_version {u : L2} (h : (u : ℝ → ℝ) =ᵐ[volume] f) : size₂ f = ‖u‖ :=
  (size₂_congr h.symm).trans (Lp.norm_def u).symm

theorem l2_dist_version {u v : L2} (hu : (u : ℝ → ℝ) =ᵐ[volume] f)
    (hv : (v : ℝ → ℝ) =ᵐ[volume] g) :
    dist u v = size₂ (fun x => f x-g x) := by
  rw [dist_eq_norm]
  exact (size₂_version ((Lp.coeFn_sub u v).trans (hu.sub hv))).symm

end PeriodicFronts
