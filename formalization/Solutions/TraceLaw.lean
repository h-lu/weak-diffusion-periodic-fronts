module
public import Solutions.TraceContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two-point inequality for smooth fields, columns and reflected fields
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

structure Law (z : ℝ) (U : ℝ → ℝ) (C : ℝ) : Prop where
  level : z ∈ levels
  positive : 0 < z
  norm : 0 ≤ C
  cont : ContinuousOn U (Icc 0 z)
  last : U z = 0
  test : ∀ x ∈ Icc 0 z, ∀ y ∈ Icc 0 z, ∀ a b : ℝ,
    (a*U x + b*U y)^2 ≤ C^2 *
      (a^2 * diag z x + 2*a*b * pair z x y + b^2 * diag z y)

theorem law_of_smooth (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z)
    (he : U z = 0) : Law z U (√(cost U z)) := by
  refine ⟨hz,hp,sqrt_nonneg _,hu.cont.mono (shorter hz),he,?_⟩
  intro x hx y hy a b
  rw [sq_sqrt (cost_nonneg U hz),← read_probe hu hz he hx,← read_probe hu hz he hy]
  exact two_tests hu hz _ _ _ _

theorem law_of_reflection (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z)
    (he : U z = 0) (S : Test) :
    Law z (reflected z U S) (cost U z * √(gram z S S)) := by
  refine ⟨hz,hp,mul_nonneg (cost_nonneg U hz) (sqrt_nonneg _),reflect_cont hu hz hp he S,
    reflect_end hu hz hp he S,?_⟩
  intro x _ y _ a b
  have hh := reflect_square hu hz S (mix a (probe z x) b (probe z y))
  rw [reflect_mix hu hz,gram_square hz] at hh
  exact hh

theorem law_of_column (hz : z ∈ levels) (hp : 0 < z) (S : Test) :
    Law z (fun x => gram z S (probe z x)) (√(gram z S S)) := by
  refine ⟨hz,hp,sqrt_nonneg _,col_cont hz hp S,?_,?_⟩
  · rw [probe,gram_mix_right hz,col_last,div_self (dist_pos hz hp).ne']
    ring
  intro x _ y _ a b
  have hh := gram_cauchy hz S (mix a (probe z x) b (probe z y))
  rw [gram_mix_right hz,gram_square hz] at hh
  rw [sq_sqrt (gram_nonneg hz S)]
  exact hh

namespace Law
variable (h : Law z U C)
include h

theorem difference (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) :
    (U x - U y)^2 ≤ C^2 * separation z x y := by
  rw [separation,stepTest,gram_square h.level]
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg,diag,pair] using h.test _ hx _ hy 1 (-1)

theorem bound (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hxy : x ≤ y) :
    (U x - U y)^2 ≤ C^2 * (distance y - distance x) := by
  have hd := separation_bound h.level h.positive hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr (Reset.distance_inc.monotoneOn
    (shorter h.level hx) (shorter h.level hy) hxy)),neg_sub] at hd
  exact (h.difference hx hy).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

theorem opposite (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*U x + -b*U y)^2 ≤ C^2 * (a^2 * diag z x + (-b)^2 * diag z y) := by
  refine (h.test x hx y hy a (-b)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_of_nonpos_right ?_) le_rfl) (sq_nonneg _))
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hb))
    (pair_nonneg h.level h.positive hx hy)

end Law

end TraceCost

end PeriodicFronts
