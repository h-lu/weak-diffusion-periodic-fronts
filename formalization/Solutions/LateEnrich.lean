module
public import Solutions.LateActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous control of the combined observation and an evaluation of opposite sign
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

def enriched (z : ℝ) (U : ℝ → ℝ) (x H r : ℝ) : Set ℝ :=
  {a | a ∈ samples z U r ∨ (0 ≤ a ∧ a*H ≤ r*x)}

def Joint (z : ℝ) (U : ℝ → ℝ) (x H T : ℝ) :=
  ∀ v ∈ Icc 0 z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (a*x-b*U v)^2 ≤ T^2*(a^2*H^2 + b^2*diag z v)

theorem Joint.samples_bound (h : Joint z U x H T) (hU : Law z U T) (hH : 0 < H)
    (ha : 0 ≤ a) (hs : a*H ≤ r*x) (hr : r^2 = 1)
    (hb : b ∈ samples z U (-r)) : a^2+b^2 ≤ T^2 := by
  obtain ⟨v,D,hv,hd,hj,hb',hy⟩ := hU.realize_sample hb
  have h₁ := mul_le_mul_of_nonneg_left hs (div_nonneg ha hH.le)
  have h₂ := mul_le_mul_of_nonneg_left hy (div_nonneg hb' hd.le)
  have ex : a/H * (a*H) = a^2 := by field_simp
  have ey : b/D * (b*D) = b^2 := by field_simp
  rw [ex] at h₁
  rw [ey] at h₂
  have hlo : a^2+b^2 ≤ r*(a/H*x-b/D*U v) := by linarith only [h₁,h₂]
  have hm : (a/H)^2*H^2 = a^2 := by field_simp
  have hn : (b/D)^2*diag z v ≤ b^2 :=
    (mul_le_mul_of_nonneg_left hj (sq_nonneg (b/D))).trans_eq (by field_simp)
  have hs' := h v hv (a/H) (b/D) (by positivity) (by positivity)
  rw [hm] at hs'
  have ht := pow_le_pow_left₀ (by positivity) hlo 2
  rw [mul_pow,hr,one_mul] at ht
  have hu := (ht.trans hs').trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) hn) (sq_nonneg T))
  nlinarith only [hu,sq_nonneg T]

end LateTrace

end PeriodicFronts
