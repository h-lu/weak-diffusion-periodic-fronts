module
public import Solutions.ReferenceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Curvature at a pressure contact near the vacuum level
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {γ m r U D P : ℝ}

def edgeTest (γ m r : ℝ) (p : ℝ → ℝ) (x : ℝ) :=
  (γ+r*(B x+m))*p x-(B x+m)

theorem edge_curvature {p : ℝ → ℝ} (hp : ContDiffAt ℝ ∞ p y)
    (hr : 0 ≤ r) (hy : 0 ≤ y) (hn : 0 < 1-r*p y) (hu : 0 < γ+r*(B y+m))
    (hm : IsLocalMax (edgeTest γ m r p) y)
    (he : (γ+r*(B y+m))*p y = B y+m)
    (ht : deriv (deriv p) y = -2*P) :
    γ ≤ (γ+r*(B y+m))^2*P := by
  let a := fun z => γ+r*(B z+m)
  let g := fun z => -2*r*z*p z+a z*deriv p z-(-2*z)
  have ha (z : ℝ) : HasDerivAt a (-2*r*z) z :=
    ((((B_deriv z).add_const m).const_mul r).const_add γ).congr_deriv (by ring)
  have hd : ∀ᶠ z in 𝓝 y, HasDerivAt (edgeTest γ m r p) (g z) z := by
    have hc : ContDiffAt ℝ 1 p y := hp.of_le (by simp)
    filter_upwards [hc.eventually (by simp)] with z hz
    exact ((ha z).fun_mul (hz.differentiableAt (by simp)).hasDerivAt).fun_sub
      ((B_deriv z).add_const m)
  have hv := (hp.differentiableAt (by simp)).hasDerivAt
  have hw := ((smooth_derivAt hp).differentiableAt (by simp)).hasDerivAt
  have hg : HasDerivAt g (-2*r*p y-4*r*y*deriv p y+a y*deriv (deriv p) y+2) y := by
    refine (((((hasDerivAt_id' y).const_mul (-2*r)).fun_mul hv).fun_add
      ((ha y).fun_mul hw)).fun_sub ((hasDerivAt_id' y).const_mul (-2))).congr_deriv ?_
    ring
  obtain ⟨h₁,h₂⟩ := spatial_max_sign hm hd hg
  have h₃ : deriv p y ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < a y from hu)
    change -2*r*y*p y+a y*deriv p y-(-2*y) = 0 at h₁
    linarith only [h₁,mul_nonneg hy hn.le]
  rw [ht] at h₂
  have h₄ : 1-r*p y ≤ a y*P := by
    linarith only [h₂,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr hy) h₃]
  have h₅ : a y*(1-r*p y) = γ := by
    change a y*p y = _ at he
    calc
      _ = a y-r*(a y*p y) := by ring
      _ = γ := by rw [he]; unfold a; ring
  change γ ≤ (a y)^2*P
  linarith only [h₅,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ a y from hu.le)]

namespace Reference
variable (R : Reference d)

def factor := 1+4/levelCut d/R.gap

def coefficient := min (R.gap/2) (1/(2*R.factor^2*R.cap))

theorem factor_pos (hs : floorS d < sLow) : 0 < R.factor := by
  have := levelCut_pos hs
  have := R.gap_pos
  unfold factor
  positivity

theorem coeff_pos (hs : floorS d < sLow) : 0 < R.coefficient := by
  have := R.factor_pos hs
  have := R.gap_pos
  have := R.cap_pos
  unfold coefficient
  positivity

theorem coeff_lt : R.coefficient < R.gap :=
  (min_le_left _ _).trans_lt (half_lt_self R.gap_pos)

theorem coeff_small (hs : floorS d < sLow) :
    (R.coefficient*R.factor)^2*R.cap < R.coefficient := by
  have he := R.coeff_pos hs
  have := R.factor_pos hs
  have := R.cap_pos
  have hh := (le_div_iff₀ (by positivity : 0 < 2*R.factor^2*R.cap)).mp
    (show R.coefficient ≤ 1/(2*R.factor^2*R.cap) from min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hh he.le,he]

theorem edge_impossible (hs : floorS d < sLow)
    (hr : r ∈ Icc 0 (4/levelCut d)) (hD : 0 < D) (hd : D*R.gap ≤ R.coefficient)
    (hP : P ≤ R.cap) (hc : R.coefficient ≤ (R.coefficient+r*D)^2*P) : False := by
  have ha := R.coeff_pos hs
  have hb := R.cap_pos
  have hg := R.gap_pos
  have hl := levelCut_pos hs
  have hu : R.coefficient+r*D ≤ R.coefficient*R.factor := by
    have hh := mul_le_mul hr.2 ((le_div_iff₀ hg).mpr hd) hD.le (by positivity)
    unfold factor
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hi := pow_le_pow_left₀ (add_nonneg ha.le (mul_nonneg hr.1 hD.le)) hu 2
  exact (R.coeff_small hs).not_ge (hc.trans ((mul_le_mul_of_nonneg_left hP (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hi hb.le)))
end Reference
end PeriodicFronts
