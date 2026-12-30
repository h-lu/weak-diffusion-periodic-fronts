module
public import Solutions.ShiftedBounds
public import ProofInterfaces.Basin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential tails of every derivative for interior approximants

The tails will agree exactly with a translate of the reference sigmoid.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d R : ℝ} {f : ℝ → ℝ}

theorem smooth_deriv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (n := ∞) (by simpa using hf)

theorem sigmoid_infty (k b : ℝ) : ContDiff ℝ ∞ (sigmoid k b) := by
  rw [show sigmoid k b = _ from funext (sigmoid_eq k b)]
  exact contDiff_const.div (contDiff_const.add
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp) (fun _ => by positivity)

theorem sigmoid_iterate (d : ℝ) (j : ℕ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ iteratedDeriv (j+1) (sigmoid 2 d) =
      fun x => deriv (sigmoid 2 d) x * p (sigmoid 2 d x) := by
  induction j with
  | zero => exact ⟨fun _ => 1,contDiff_const,by simp⟩
  | succ j ih =>
    obtain ⟨p,hp,he⟩ := ih
    let g := fun r => 2 * (1 - 2*r) * p r + deriv p r * (2 * r * (1-r))
    refine ⟨g,?_,?_⟩
    · have hd := smooth_deriv hp
      unfold g
      fun_prop
    rw [iteratedDeriv_succ,he]
    funext x
    have hv := (sigmoid_deriv_hasDerivAt 2 d x).fun_mul
      (((hp.differentiable (by simp)) _).hasDerivAt.comp x (sigmoid_hasDerivAt 2 d x))
    refine hv.deriv.trans ?_
    simp only [g,Function.comp_apply]
    ring

theorem sigmoid_far (d x : ℝ) (h : |d| < |x|) :
    |sigmoid 2 d x - step x| ≤ exp (-2*|x-d|) ∧
    |deriv (sigmoid 2 d) x| ≤ 2 * exp (-2*|x-d|) := by
  have hh := sigmoid_bounds 2 d x
  rw [(sigmoid_hasDerivAt 2 d x).deriv,abs_of_pos
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hh.1) (sub_pos.mpr hh.2)),step]
  split_ifs with hx
  · have hdx := (le_abs_self d).trans_lt (h.trans_le (abs_of_pos hx).le)
    rw [abs_of_pos (sub_pos.mpr hdx),abs_of_neg (sub_neg.mpr hh.2),neg_sub]
    have hl : 1-sigmoid 2 d x ≤ exp (-2*(x-d)) := by
      simpa only [sigmoid,show (2:ℝ)/2 = 1 by norm_num,one_mul,ref_sym,
        mul_neg,neg_mul] using ref_upper (-(x-d))
    exact ⟨hl,mul_le_mul (mul_le_of_le_one_right (by norm_num) hh.2.le)
      hl (sub_nonneg.mpr hh.2.le) (by norm_num)⟩
  have hxd : x < d := by
    rw [abs_of_nonpos (le_of_not_gt hx)] at h
    linarith only [h,neg_le_abs d]
  rw [sub_zero,abs_of_pos hh.1,abs_of_neg (sub_neg.mpr hxd),neg_mul_neg]
  have hl : sigmoid 2 d x ≤ exp (2*(x-d)) := by
    simpa only [sigmoid,show (2:ℝ)/2 = 1 by norm_num,one_mul] using ref_upper (x-d)
  exact ⟨hl,(mul_le_of_le_one_right (by have := hh.1; positivity)
    (sub_le_self _ hh.1.le)).trans (mul_le_mul_of_nonneg_left hl (by norm_num))⟩


theorem interior_of_sigmoid_tail {x : X d} (he : f =ᵐ[volume] density (base x))
    (hf : ContDiff ℝ ∞ f) (hi : ∀ z, 0 < f z ∧ f z < 1)
    (hr : ∀ z, R < |z| → f z = sigmoid 2 d z) : InteriorDatum x := by
  refine ⟨f,he,hf,hi,2,by norm_num,?_⟩
  intro j
  obtain ⟨p,hp,hj⟩ := sigmoid_iterate d j
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  have hb := (norm_nonneg _).trans (hB 0 (left_mem_Icc.mpr zero_le_one))
  let g (z : ℝ) := (1 + |iteratedDeriv (j+1) f z|) / exp (-2 * |z-d|)
  have hc : Continuous g := (continuous_const.add
    (hf.continuous_iteratedDeriv _ (by simp)).abs).div
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id'.sub continuous_const).abs)) (fun _ => (exp_pos _).ne')
  let r := max R |d|
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M (1+2*B),lt_max_of_lt_right (by positivity),?_⟩
  intro z
  rcases le_or_gt |z| r with hz|hz
  · have hi' : |f z - step z| ≤ 1 := by
      rw [step,abs_le]
      split <;> constructor <;> linarith [(hi z).1,(hi z).2]
    refine (add_le_add hi' (le_refl _)).trans ((div_le_iff₀ (exp_pos _)).mp ?_)
    exact ((le_abs_self (g z)).trans (hM z (abs_le.mp hz))).trans (le_max_left _ _)
  have hn : f =ᶠ[𝓝 z] sigmoid 2 d := by
    filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds
      ((le_max_left _ _).trans_lt hz))] with a ha
    exact hr _ ha
  have hq := sigmoid_far d z ((le_max_right _ _).trans_lt hz)
  have hl := sigmoid_bounds 2 d z
  rw [hn.eq_of_nhds,hn.iteratedDeriv_eq,hj,abs_mul]
  refine (add_le_add hq.1 (mul_le_mul hq.2 (hB _ ⟨hl.1.le,hl.2.le⟩)
    (abs_nonneg _) (by positivity))).trans ?_
  rw [show ∀ a : ℝ, a + 2*a*B = (1+2*B)*a from fun a => by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end PeriodicFronts
