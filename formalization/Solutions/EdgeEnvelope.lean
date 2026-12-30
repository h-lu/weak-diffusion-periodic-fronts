module
public import Solutions.EdgeOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Exact exponential bounds at both ends in physical distance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
variable {c L : ℝ}

/-- At a nonnegative level the ratio (1-y)/(1+y) encodes precisely
twice the stretched distance in its exponent. -/
theorem ratio_exact (hy : y ∈ levels) :
    1-y = (1+y)*exp (-2*artanh y) := by
  have h := levels_open hy
  have hp : 0 < 1+y := by linarith only [h.1]
  have hq := sub_pos.mpr h.2
  rw [artanh_eq_half_log ⟨h.1.le,h.2.le⟩,
    show -2 * (1 / 2 * log ((1+y)/(1-y))) = -log ((1+y)/(1-y)) by ring,
    exp_neg,exp_log (div_pos hp hq),inv_div,mul_div_cancel₀ _ hp.ne']

theorem through_level (hy : y ∈ levels) (hl : |c*x-artanh y| ≤ L) :
    (1-y)/2 ∈ Icc (exp (-2*L)/2 * exp (-2*c*x)) (exp (2*L)*exp (-2*c*x)) ∧
    B y ∈ Icc (exp (-2*L)*exp (-2*c*x)) (4*exp (2*L)*exp (-2*c*x)) := by
  have he : exp (-2*L)*exp (-2*c*x) ≤ exp (-2*artanh y) := by
    rw [← exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hl).1])
  have hf : exp (-2*artanh y) ≤ exp (2*L)*exp (-2*c*x) := by
    rw [← exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hl).2])
  have hx := exp_pos (-2*artanh y)
  have h₁ : exp (-2*artanh y) ≤ 1-y := by
    rw [ratio_exact hy]
    exact le_mul_of_one_le_left hx.le (by linarith only [hy.1])
  have h₂ : 1-y ≤ 2*exp (-2*artanh y) := by
    rw [ratio_exact hy]
    exact mul_le_mul_of_nonneg_right (by linarith only [hy.2]) hx.le
  have h₃ : 1-y ≤ B y := by
    rw [B]
    nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hy.2.le)]
  have h₄ : B y ≤ 2*(1-y) := by rw [B]; nlinarith only [sq_nonneg (1-y)]
  exact ⟨⟨by linarith only [h₁,he],by linarith only [h₂,hf]⟩,
    he.trans (h₁.trans h₃),by linarith only [h₄,h₂,hf]⟩

/-- Read the actual density at physical distance x and invert this level. -/
def coord (d : ℝ) (n : ST) (t x : ℝ) := artanh (levelFn d n t x)

theorem coord_eq (hn : FullProfile ε Y n) (t x : ℝ) :
    edgePosition d n t (coord d n t x) = x := by
  rw [edgePosition,coord,tanh_artanh (hn.level_mem t x),hn.quantile_level]

theorem coord_weight (hn : FullProfile ε Y n) (t x : ℝ) :
    stretchWeight (coord d n t x) = B (levelFn d n t |x|) := by
  rw [stretchWeight,coord,tanh_artanh (hn.level_mem t x)]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,hn.level_odd]
  simp only [B,neg_sq]

/-- A bound used at all phases. It is taken directly from the flux calculation. -/
def Located (d : ℝ) (n : ST) (c L : ℝ) : Prop :=
  ∀ t x : ℝ, 0 ≤ x → |c * edgePosition d n t x-x| ≤ L

theorem level_bounds (hn : FullProfile ε Y n) (hl : Located d n c L) (t : ℝ) (hx : 0 ≤ x) :
    1-n t (d+x) ∈ Icc (exp (-2*L)/2 * exp (-2*c*x)) (exp (2*L)*exp (-2*c*x)) ∧
    B (levelFn d n t x) ∈ Icc (exp (-2*L)*exp (-2*c*x)) (4*exp (2*L)*exp (-2*c*x)) := by
  have hy : levelFn d n t x ∈ levels := by
    have hh := (hn.level_inc t).monotone hx
    rw [hn.level_zero] at hh
    exact ⟨hh,(hn.level_mem t x).2⟩
  have hh := hl t (coord d n t x) (artanh_nonneg hy.1)
  rw [coord_eq hn] at hh
  have he := through_level hy hh
  rw [show (1-levelFn d n t x)/2 = 1-n t (d+x) by unfold levelFn; ring] at he
  exact he

theorem width_bounds (hn : FullProfile ε Y n) (hl : Located d n c L) (t x : ℝ) :
    stretchWeight (coord d n t x) ∈
      Icc (exp (-2*L)*exp (-2*c*|x|)) (4*exp (2*L)*exp (-2*c*|x|)) := by
  rw [coord_weight hn]
  exact (level_bounds hn hl t (abs_nonneg x)).2

theorem slope_lower {k M : ℝ} (h : Realized k M ε η Y n) (hk : 0 < k) (hM : 0 < M)
    (hl : Located d n c L) (t x : ℝ) :
    exp (-2*L)*(M⁻¹/2)*exp (-2*c*|x-d|) ≤ deriv (n t) x := by
  have hi := (h.pressure_range hk t (coord d n t (x-d))).1
  have he := h.profile.edge_density t (coord d n t (x-d))
  rw [coord_eq h.profile,add_sub_cancel] at he
  rw [he,mul_right_comm]
  exact mul_le_mul (width_bounds h.profile hl t (x-d)).1
    (div_le_div_of_nonneg_right hi (by norm_num)) (by positivity)
      (B_pos (stretch_mem _)).le

end Edge
end PeriodicFronts
