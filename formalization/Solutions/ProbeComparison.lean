module
public import Solutions.ProbePeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted comparison at any endpoint of the strip
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

open Transport
variable {n m₀ : ST} {Z : ℝ → X d}

theorem bulk_anti (h : a ≤ b) (ν : ℝ) (p q : X d) :
    bulk ν b p q ≤ gapAt ν a p q := by
  refine le_trans (b := bulk ν a p q) ?_ (le_add_of_nonneg_left
    (mul_nonneg (exp_pos _).le (hDist_nonneg _ _)))
  apply integral_mono (bulk_int _ _ _ _) (bulk_int _ _ _ _)
  intro x
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (spread_pos ν (x-d)).le
    (add_pos (exp_pos a) (spread_pos ν (x-d))) (add_le_add (exp_le_exp.mpr h) le_rfl))
    (abs_nonneg _)

def overhead (d ε ν M K T : ℝ) := 1+T*(exp (excursion ε ν M T)*totalCost d ν M K)

structure Comparison (ε ν M K T D : ℝ) (Y Z : ℝ → X d) (n m : ST) : Prop where
  rate : 0 < ν
  cap : 0 < M
  tail : 0 < K
  size : 0 ≤ D
  field : Continuous (electric Z)
  bound : ∀ t, |F (electric Z t)| ≤ M
  left : ContinuousWithinAt Y (Ici 0) 0
  right : ContinuousWithinAt Z (Ici 0) 0
  law : Drift ε (diff n m) (drift (electric Y) n m) (forcing (electric Y) (electric Z) m)
  data : ∀ t ∈ Ioc (0:ℝ) T, Data d ε ν M K t (electric Y) (electric Z) n m
  ae : ∀ t, 0 < t → diff n m t =ᵐ[volume] deltaN (Y t) (Z t)
  near : ∀ t ∈ Icc (0:ℝ) T, dist (Y t) (Z t) ≤ D

theorem Comparison.endpoint (h : Comparison ε ν M K T D Y Z n m₀)
    (ha : a ∈ Icc (0:ℝ) T) (r b : ℝ) (hb : b ≤ motion ε ν (electric Z) a r 0) :
    gapAt ν r (Y a) (Z a) ≤ gapAt ν b (Y 0) (Z 0) + exp (-r)*(overhead d ε ν M K T * D) := by
  let H := excursion ε ν M T
  have hs := motion_dt h.field ε ν a r
  have ht := probe_test hs (speed_cont h.field ε ν) d ν
  have hm := fun t (h₀ : t ∈ Icc (0:ℝ) T) =>
    motion_bound h.field h.law.pos h.rate h.cap h.bound ha h₀ r
  have hh := probe_budget h.law ht h.rate h.cap h.tail h.size h.data h.ae h.near hm
  have hu := probe_estimate h.law ht hh h.left h.right
    (hs 0).continuousAt.continuousWithinAt h.ae ha
  rw [motion_end] at hu
  have hi := mul_le_mul_of_nonneg_right ha.2
    (transport_nonneg h.rate h.cap h.tail h.size d r H)
  have hg := hu.trans (add_le_add (bulk_anti hb ν _ _) hi)
  have ho := mul_le_mul_of_nonneg_left ((hDist_le_dist _ _).trans (h.near a ha)) (exp_pos (-r)).le
  refine (add_le_add ho hg).trans ?_
  unfold transportBound overhead
  dsimp only [H]
  exact le_of_eq (by ring)

end Attract

end PeriodicFronts
