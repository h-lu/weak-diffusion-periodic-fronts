module
public import Solutions.LargeFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for values and slopes of smooth representatives

The estimates use only the jet part of the original metric. Classical
derivatives are bounded in L² via the weak increment identities, then
integration of the derivative of the square gives the pointwise bounds.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Real Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d C D : ℝ} {f g : ℝ → ℝ} {p q : X d}

theorem point_trace (hd : ∀ x, HasDerivAt f (g x) x) (hf : Bound₂ f C)
    (hg : Bound₂ g D) (x : ℝ) : |f x| ≤ C+D := by
  have h₁ : Integrable (fun z => 2*(f z * g z)) := (hf.1.integrable_mul hg.1).const_mul _
  have h₂ : Integrable (fun z => f z ^ 2) :=
    (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mp hf.1
  have h₃ (z : ℝ) (_ : z ∈ Iic x) :
      HasDerivAt (fun z => f z ^ 2) (2*(f z*g z)) z :=
    ((hd z).fun_pow 2).congr_deriv (by ring)
  have he := integral_Iic_of_hasDerivAt_of_tendsto' h₃ h₁.integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic h₃ h₁.integrableOn h₂.integrableOn)
  rw [sub_zero,integral_const_mul] at he
  have hi : (∫ z in Iic x, f z * g z) ≤ C*D := by
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    exact (setIntegral_le_integral (hf.1.integrable_mul hg.1).abs
      (Eventually.of_forall fun _ => abs_nonneg _)).trans
        ((l2_pair_abs hf.1 hg.1).trans (mul_le_mul hf.2 hg.2 (size₂_nn _) hf.nn))
  apply le_of_sq_le_sq _ (add_nonneg hf.nn hg.nn)
  rw [sq_abs]
  linarith [sq_nonneg C,sq_nonneg D]

theorem smooth_difference (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : f =ᵐ[volume] density (base p)) (hq : g =ᵐ[volume] density (base q)) :
    Bound₂ (f-g) (dist (jet p).fst (jet q).fst) ∧
    Bound₂ (deriv (f-g)) (dist (jet p).snd.fst (jet q).snd.fst) ∧
    Bound₂ (deriv (deriv (f-g))) (dist (jet p).snd.snd (jet q).snd.snd) := by
  have he : f-g =ᵐ[volume] deltaN p q := hp.sub hq
  have h₁ := ((dxX_slide p).sub (dxX_slide q)).congr he.symm
  have h₂ := (dxxX_slide p).sub (dxxX_slide q)
  have h₃ := hf.sub hg
  have hc : ContDiff ℝ 1 (deriv (f-g)) := h₃.deriv'
  refine ⟨⟨(density_difference₂ _ _).1.ae_eq he.symm,?_⟩,?_,?_⟩
  · unfold jet
    rw [l2_dist_version p.property.1 q.property.1]
    simp only [sub_sub_sub_cancel_right]
    exact (size₂_congr he).le
  · have hj : size₂ (fun z => dxX p z - dxX q z) = dist (jet p).snd.fst (jet q).snd.fst :=
      jet_entry_dist p q 1
    refine bound₂_derivLimit hc.continuous (derivLimit_one (h₃.differentiable (by norm_num)))
      (fun a ha => ?_)
    rw [← hj,diffN_one,pow_one]
    exact h₁.inc_bound ha
  have hj : size₂ (fun z => dxxX p z - dxxX q z) = dist (jet p).snd.snd (jet q).snd.snd :=
    jet_entry_dist p q 2
  rw [← hj]
  exact bound₂_derivLimit (hc.continuous_deriv (by norm_num)) (double_slope_limit h₃)
    (fun _ ha => h₁.double_bound h₂ ha)

theorem point_gap (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : f =ᵐ[volume] density (base p)) (hq : g =ᵐ[volume] density (base q)) (x : ℝ) :
    |f x-g x| ≤ 2*dist (jet p) (jet q) ∧
    |deriv f x-deriv g x| ≤ 2*dist (jet p) (jet q) := by
  obtain ⟨h₁,h₂,h₃⟩ := smooth_difference hf hg hp hq
  have hc : ContDiff ℝ 1 (deriv (f-g)) := (hf.sub hg).deriv'
  have hd := (hf.sub hg).differentiable (by norm_num)
  have he := point_trace (fun z => (hd z).hasDerivAt) h₁ h₂ x
  have hi := point_trace (fun z => (hc.differentiable (by norm_num) z).hasDerivAt) h₂ h₃ x
  rw [deriv_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)] at hi
  constructor
  · refine he.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow,jet_dist_sq]
    nlinarith [sq_nonneg (dist (jet p).fst (jet q).fst-dist (jet p).snd.fst (jet q).snd.fst)]
  refine hi.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,jet_dist_sq]
  nlinarith [sq_nonneg (dist (jet p).snd.fst (jet q).snd.fst-dist (jet p).snd.snd (jet q).snd.snd)]

end PeriodicFronts
