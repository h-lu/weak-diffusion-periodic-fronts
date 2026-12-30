module
public import Solutions.JetEstimates
public import Solutions.Mixtures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform derivative bounds for wide sigmoids

Only the zeroth component of the Sobolev distance can grow like the
square root of the width.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {a d k : ℝ} {f : ℝ → ℝ}

theorem scaled_size₂ (hc : Continuous f) (hf : MemLp f 2 volume)
    (ha : 0 < a) (ha' : a ≤ 1) (d : ℝ) :
    size₂ (fun z => a * f (a*(z-d))) ≤ size₂ f := by
  have hm := memL2_dilate hc hf ha.ne' d
  apply le_of_sq_le_sq _ (size₂_nn _)
  rw [size₂_scale,abs_of_pos ha,mul_pow,size₂_sq hm,
    integral_sub_right_eq_self (fun x => f (a*x)^2),
    Measure.integral_comp_mul_left (fun x => f x^2),
    abs_of_pos (inv_pos.mpr ha),smul_eq_mul,← size₂_sq hf, ← mul_assoc,
    show a^2*a⁻¹ = a by field_simp]
  exact mul_le_of_le_one_left (sq_nonneg _) ha'

theorem sigmoid_size₂ (hk : 0 < k) (hk' : k ≤ 2) (d : ℝ) :
    size₂ (deriv (sigmoid k d)) ≤ size₂ refD ∧
    size₂ (deriv (deriv (sigmoid k d))) ≤ size₂ refDD := by
  have hp := half_pos hk
  have he : k/2 ≤ 1 := by linarith
  rw [sigmoid_deriv2,sigmoid_deriv]
  refine ⟨scaled_size₂ refD_cont refD_mem hp he d,?_⟩
  have hd := scaled_size₂ refDD_cont refDD_mem hp he d
  rw [size₂_scale,abs_of_pos hp] at hd
  rw [size₂_scale,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (show (k/2)^2 ≤ k/2 by rw [sq]; exact mul_le_of_le_one_right hp.le he) (size₂_nn _)).trans hd

theorem sigmoid_diffSize {y : X d} (hy : density (base y) =ᵐ[volume] sigmoid k d)
    (hk : 0 < k) (hk' : k ≤ 2) :
    size₂ (dxX y) ≤ size₂ refD ∧ size₂ (dxxX y) ≤ size₂ refDD := by
  have hc := sigmoid_smooth k d
  have h₁ : ContDiff ℝ 1 (deriv (sigmoid k d)) := hc.deriv'
  have h₂ := h₁.continuous_deriv (by norm_num)
  have hx := (slideDerivative_of_deriv
    (fun z => (hc.differentiable (by norm_num) z).hasDerivAt) h₁.continuous
      (sigmoid_deriv_mem hk d)).congr hy.symm
  have hxx := slideDerivative_of_deriv
    (fun z => (h₁.differentiable (by norm_num) z).hasDerivAt) h₂
      (sigmoid_deriv2_mem hk d)
  obtain ⟨ha,hb⟩ := sigmoid_size₂ hk hk' d
  constructor
  · refine (dxX_slide y).strong.le fun h hh => ?_
    rw [pow_one]
    exact (hx.inc_bound hh).weaken (mul_le_mul_of_nonneg_right ha hh.le)
  exact ((dxX_slide y).strong_two (dxxX_slide y)).le fun h hh =>
    (hx.double_bound hxx hh).weaken (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

def derivativeCap (x : X d) :=
  (size₂ refD + size₂ (dxX x)) + (size₂ refDD + size₂ (dxxX x))

theorem sigmoid_jet_le (x : X d) {y : X d} (hy : density (base y) =ᵐ[volume] sigmoid k d)
    (hk : 0 < k) (hk' : k ≤ 2) :
    dist (jet y) (jet x) ≤ √(dist (base y) (base x)) + derivativeCap x := by
  obtain ⟨h₁,h₂⟩ := sigmoid_diffSize hy hk hk'
  have hv := size₂_sub (dxX_slide y).mem (dxX_slide x).mem
  have hw := size₂_sub (dxxX_slide y).mem (dxxX_slide x).mem
  have he₁ := jet_entry_dist y x 1
  have he₂ := jet_entry_dist y x 2
  norm_num [jetEntry] at he₁ he₂
  change size₂ (dxX y - dxX x) = _ at he₁
  change size₂ (dxxX y - dxxX x) = _ at he₂
  unfold derivativeCap
  linarith only [jet_dist_le y x, jet_zero_estimate y x,hv,hw,he₁,he₂,h₁,h₂]

def wide (x : X d) (L : ℝ) : X d := by
  classical
  exact if h : 0 < L then
    (sigmoid_state (show 0 < 2/L by positivity) d (field (base x))).choose else x

theorem wide_spec (x : X d) {L : ℝ} (hL : 0 < L) :
    density (base (wide x L)) =ᵐ[volume] sigmoid (2/L) d ∧
    field (base (wide x L)) = field (base x) := by
  rw [wide,dite_eq_left hL]
  exact (sigmoid_state (show 0 < 2/L by positivity) d (field (base x))).choose_spec

theorem wide_observe (x : X d) {L : ℝ} (hL : 0 < L) :
    observe (base (wide x L)) = floorS d + 2*L * log (1+exp (-(2/L)*|d|)) := by
  rw [sigmoid_sensor (by positivity : 0 < 2/L) (wide_spec x hL).1]
  rw [show (4 : ℝ) / (2/L) = 2*L by field_simp; ring]

theorem wide_dist (x : X d) {L : ℝ} (hL : 0 < L) :
    dist (base (wide x L)) (base x) ≤
      floorS d / 2 + L * log 2 + d + ‖(base x).val.fst‖ := by
  have he := (wide_spec x hL).2
  unfold field at he
  rw [Subtype.dist_eq,ambient_dist,he,sub_self,abs_zero,add_zero,dist_eq_norm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_excess,wide_observe x hL]
  have ht : exp (-(2/L)*|d|) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _))
  have hl := log_le_log (by positivity : 0 < 1+exp (-(2/L)*|d|))
    (show 1+exp (-(2/L)*|d|) ≤ 2 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hl hL.le]

end PeriodicFronts
