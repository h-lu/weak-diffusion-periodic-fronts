module
public import Solutions.TraceLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transferring the simultaneous one-sided bounds to a reflected test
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

variable {U : ℝ → ℝ}

theorem diag_last (hz : z ∈ levels) (hp : 0 < z) : diag z z = 0 :=
  le_antisymm ((diag_near_end hz hp (right_mem_Icc.mpr hz.1)).trans_eq (sub_self _))
    (diag_nonneg hz _)

namespace Law
variable (h : Law z U T)
include h

theorem realize_sample (hs : a ∈ samples z U r) :
    ∃ x C, x ∈ Icc 0 z ∧ 0 < C ∧ diag z x ≤ C^2 ∧ 0 ≤ a ∧ a*C ≤ r*U x := by
  rcases hs with rfl|hs
  · exact ⟨z,1,right_mem_Icc.mpr h.level.1,one_pos,
      (diag_last h.level h.positive).le.trans (sq_nonneg _),le_rfl,by rw [h.last,zero_mul,mul_zero]⟩
  exact hs

theorem cost_of_samples (hₐ : a ∈ samples z U 1) (hᵦ : b ∈ samples z U (-1)) :
    a^2+b^2 ≤ T^2 := by
  obtain ⟨x,C,hx,hc,hi,ha,h₁⟩ := h.realize_sample hₐ
  obtain ⟨y,D,hy,hd,hj,hb,h₂⟩ := h.realize_sample hᵦ
  rw [one_mul] at h₁
  rw [neg_one_mul] at h₂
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
  have hk := mul_le_mul_of_nonneg_left (add_le_add hm hn) (sq_nonneg T)
  have hs := ((pow_le_pow_left₀ (by positivity) hlo 2).trans
    (h.opposite hx hy (by positivity) (by positivity))).trans hk
  nlinarith only [hs,sq_nonneg T]

theorem split :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ T^2 ∧
      controls z U a ∧ controls z (fun x => -U x) b := by
  obtain ⟨hA,hB,ha,hb,hu⟩ := two_sups (zero_sample z U 1) (zero_sample z U (-1))
    (fun _ ha _ hb => h.cost_of_samples ha hb)
  exact ⟨_,_,ha,hb,hu,by simpa only [one_mul] using control_sup hA ha,
    by simpa only [neg_one_mul] using control_sup hB hb⟩

end Law

end TraceCost

end PeriodicFronts
