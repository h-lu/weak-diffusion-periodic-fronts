module
public import Solutions.TraceHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous constraints on opposite signs of a weighted trace
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {U : ℝ → ℝ} {D : ℝ}

/-- Admissible positive observations of either sign. Zero is always admissible. -/
def samples (z : ℝ) (U : ℝ → ℝ) (r : ℝ) : Set ℝ :=
  {v | v = 0 ∨ ∃ x C, x ∈ Icc 0 z ∧ 0 < C ∧ diag z x ≤ C^2 ∧ 0 ≤ v ∧ v*C ≤ r*U x}

theorem zero_sample (z : ℝ) (U : ℝ → ℝ) (r : ℝ) : 0 ∈ samples z U r := Or.inl rfl

theorem two_squares (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z) (he : U z = 0)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hc : 0 < C) (hd : 0 < D)
    (hi : diag z x ≤ C^2) (hj : diag z y ≤ D^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : a*C ≤ U x) (h₂ : b*D ≤ -U y) :
    a^2 + b^2 ≤ cost U z := by
  have h := two_tests hu hz (a/C) (probe z x) (-(b/D)) (probe z y)
  rw [read_probe hu hz he hx,read_probe hu hz he hy] at h
  have hu₁ := mul_le_mul_of_nonneg_left h₁ (div_nonneg ha hc.le)
  have hu₂ := mul_le_mul_of_nonneg_left h₂ (div_nonneg hb hd.le)
  have ex : a/C * (a*C) = a^2 := by field_simp
  have ey : b/D * (b*D) = b^2 := by field_simp
  rw [ex] at hu₁
  rw [ey] at hu₂
  have hlo : a^2+b^2 ≤ a/C * U x + -(b/D) * U y := by linarith only [hu₁,hu₂]
  have hm : (a/C)^2 * diag z x ≤ a^2 :=
    (mul_le_mul_of_nonneg_left hi (sq_nonneg (a/C))).trans_eq (by field_simp)
  have hn : (-(b/D))^2 * diag z y ≤ b^2 := by
    rw [neg_sq]
    exact (mul_le_mul_of_nonneg_left hj (sq_nonneg (b/D))).trans_eq (by field_simp)
  have hh : 2*(a/C)*(-(b/D))*pair z x y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity)))
      (pair_nonneg hz hp hx hy)
  have hk := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_of_le_of_nonpos hm hh) hn) (cost_nonneg U hz)
  have hs := ((pow_le_pow_left₀ (by positivity) hlo 2).trans h).trans hk
  nlinarith only [hs,cost_nonneg U hz]

theorem samples_bound (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z) (he : U z = 0)
    (ha : a ∈ samples z U 1) (hb : b ∈ samples z U (-1)) :
    a^2 + b^2 ≤ cost U z := by
  rcases ha with rfl|⟨x,C,hx,hc,hi,ha,h₁⟩ <;>
    rcases hb with rfl|⟨y,D,hy,hd,hj,hb,h₂⟩
  · simpa using cost_nonneg U hz
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    have hs := ((pow_le_pow_left₀ (by positivity) h₂ 2).trans
      (by rw [neg_one_mul,neg_sq]; exact eval_square hu hz he hy)).trans
        (mul_le_mul_of_nonneg_left hj (cost_nonneg U hz))
    simpa [mul_pow] using hs
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
    have hs := ((pow_le_pow_left₀ (by positivity) h₁ 2).trans
      (by rw [one_mul]; exact eval_square hu hz he hx)).trans
        (mul_le_mul_of_nonneg_left hi (cost_nonneg U hz))
    simpa [mul_pow] using hs
  exact two_squares hu hz hp he hx hy hc hd hi hj ha hb
    (by simpa using h₁) (by simpa using h₂)

end TraceCost

end PeriodicFronts
