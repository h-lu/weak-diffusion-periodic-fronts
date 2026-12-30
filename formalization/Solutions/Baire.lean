module
public import Solutions.SmoothVariation
public import Solutions.CompleteRegular
public import Solutions.SmoothStrips
public import Solutions.StrictInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth strictly interior data are dense in both physical spaces

A short interval of actual evolution first produces smooth data with a
strict interior margin on any fixed compact set. The error in replacing
the tails by a sigmoid is corrected by a fixed unit-integral bump.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t : ℝ} {f n : ℝ → ℝ} {x : X d}

theorem CutRegular.error (h : CutRegular f) (i : ℕ) : CutRegular (cutError f i) := by
  have hz := cutError_zero h.smooth.continuous h.integrable
  have hm := (farCut_vanish.mul h.smooth.continuous h.zero).sub
    ((VanishFactor.const (cutMass_zero h.smooth.continuous h.integrable)).mul
      massBump_smooth.continuous
      (massBump_smooth.continuous.memLp_of_hasCompactSupport (p := 2) massBump_support))
  exact ⟨cutError_smooth h.smooth i,memLp_one_iff_integrable.mp (hz.mem i),
    hm.mem i,h.d.mem i,h.dd.mem i⟩

theorem CutRegular.error_tendsto (h : CutRegular f) :
    Tendsto (fun i => ‖(h.error i).vector 0‖) atTop (𝓝 0) := by
  have hz := cutError_zero h.smooth.continuous h.integrable
  have hm := (farCut_vanish.mul h.smooth.continuous h.zero).sub
    ((VanishFactor.const (cutMass_zero h.smooth.continuous h.integrable)).mul
      massBump_smooth.continuous
      (massBump_smooth.continuous.memLp_of_hasCompactSupport (p := 2) massBump_support))
  have hl := (hz.tendsto_abs.add_const |(0:ℝ)|).add
    ((hm.tendsto_size₂.add h.d.tendsto_size₂).add h.dd.tendsto_size₂)
  simp only [abs_zero,add_zero] at hl
  refine squeeze_zero (fun i => norm_nonneg _) ?_ hl
  intro i
  simpa only [abs_zero,add_zero] using! (h.error i).norm_bound 0

theorem cutRegular_sigmoid (d : ℝ) (hc : ContDiff ℝ ∞ n)
    (hi : Integrable (fun z => n z - step z)) (hr : ∀ z, 0 < n z ∧ n z < 1)
    (hd : MemLp (deriv n) 2 volume) (hd' : MemLp (deriv (deriv n)) 2 volume) :
    CutRegular (fun z => sigmoid 2 d z - n z) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  have he := ((sigmoid_mass h₂ d).1.sub hi)
  change Integrable (fun z => (sigmoid 2 d z - step z) - (n z - step z)) at he
  simp only [sub_sub_sub_cancel_right] at he
  have h₁ := sigmoid_infty 2 d
  have h : deriv (fun z => sigmoid 2 d z - n z) = fun z =>
      deriv (sigmoid 2 d) z - deriv n z :=
    funext fun z => (((h₁.differentiable (by simp)) z).hasDerivAt.fun_sub
      ((hc.differentiable (by simp)) z).hasDerivAt).deriv
  refine ⟨h₁.sub hc,he,mem_two_of_uniform he (M := 1) ?_,?_,?_⟩
  · intro z
    rw [abs_le]
    obtain ⟨hl,hh⟩ := sigmoid_bounds 2 d z
    constructor <;> linarith [(hr z).1,(hr z).2]
  · rw [h]
    exact (sigmoid_deriv_mem h₂ d).sub hd
  rw [h,show deriv (fun z => deriv (sigmoid 2 d) z - deriv n z) =
    (fun z => deriv (deriv (sigmoid 2 d)) z - deriv (deriv n) z) from
    funext fun z => ((((smooth_deriv h₁).differentiable (by simp)) z).hasDerivAt.fun_sub
        (((smooth_deriv hc).differentiable (by simp)) z).hasDerivAt).deriv]
  exact (sigmoid_deriv2_mem h₂ d).sub hd'

theorem smooth_interior_closure (hv : n =ᵐ[volume] density (base x)) (hc : ContDiff ℝ ∞ n)
    (hr : ∀ z, 0 < n z ∧ n z < 1)
    (hd : MemLp (deriv n) 2 volume) (hd' : MemLp (deriv (deriv n)) 2 volume) :
    x ∈ closure {x : X d | InteriorDatum x} := by
  let f (z : ℝ) := sigmoid 2 d z - n z
  have hi : Integrable (fun z => n z - step z) :=
    (excess_integrable _).congr (hv.symm.sub (EventuallyEq.refl _ _))
  have h : CutRegular f := cutRegular_sigmoid d hc hi hr hd hd'
  have ha := cutError_interior hc.continuous hr (sigmoid_bounds 2 d) rfl
    h.smooth.continuous h.integrable
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  obtain ⟨i,hh,hb⟩ := (ha.and (h.error_tendsto.eventually_lt_const hδ)).exists
  have ht := (h.error i).tangent d 0 (cutError_mass h.smooth.continuous h.integrable i)
  have he := (h.error i).vector_ae 0
  obtain ⟨y,hy,hy'⟩ := ht.realize x (by
    filter_upwards [hv,he] with z hz hz'
    rw [← hz,hz']
    exact ⟨(hh z).1.le,(hh z).2.le⟩)
  refine ⟨y,?_,?_⟩
  · refine interior_of_sigmoid_tail (f := fun z => n z + cutError f i z)
      (R := 2*(i+1)) ?_ (hc.add (cutError_smooth h.smooth i)) hh ?_
    · filter_upwards [hv,hy'.trans he] with z hz hz'
      dsimp only [deltaN] at hz'
      rw [hz,← hz',add_sub_cancel]
    intro z hz
    rw [cutError,farCut_one _ hz.le,massBump_zero (by
      linarith [Nat.cast_nonneg (α := ℝ) i]),one_mul,mul_zero,sub_zero]
    exact add_sub_cancel _ _
  rw [dist_comm,← dist_coords,hy,dist_eq_norm,add_sub_cancel_right]
  exact hb


theorem evolveX_interior_closure (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    evolveX hε hη q t ∈ closure {x : X d | InteriorDatum x} := by
  obtain ⟨hd,hd'⟩ := evolveN_deriv₂ hε hη q ht
  refine smooth_interior_closure ?_ (evolveN_smooth hε hη q ht) (evolveN_strict hε hη q ht) hd hd'
  rw [evolveX_base hε hη q ht]
  exact evolveN_ae hε hη q ht

theorem interior_denseX (d : ℝ) : Dense {x : X d | InteriorDatum x} := by
  intro x
  have hl := ((evolveX_cont_zero one_pos one_pos x).mono Ioi_subset_Ici_self).tendsto
  rw [evolveX_zero] at hl
  apply isClosed_closure.mem_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact evolveX_interior_closure _ _ _ ht

theorem interior_denseD (d : ℝ) : Dense (base '' {x : X d | InteriorDatum x}) := by
  intro q
  have hl := (((evolveD_mild one_pos one_pos q).2.1 0 le_rfl).mono Ioi_subset_Ici_self).tendsto
  rw [evolveD_zero] at hl
  apply isClosed_closure.mem_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← evolveX_base one_pos one_pos q ht]
  exact image_closure_subset_closure_image (continuous_base d)
    (mem_image_of_mem _ (interior_denseX d _))

theorem baire_goal : BaireGoal := fun d =>
  ⟨completeD d,completeX d,interior_denseX d,interior_denseD d⟩

end PeriodicFronts
