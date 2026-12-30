module
public import Solutions.CappedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Choosing a real lift of nearest phases at successive physical times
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

def Rephase (L : ℝ) (Φ : ℝ → X d) : Prop :=
  ∀ p : X d, ∀ t, ∃ s, dist p (Φ s) = distZero p Φ ∧ |s-t| ≤ L*dist p (Φ t)

structure Nearest (T L s : ℝ) (Y Φ : ℝ → X d) (θ : ℕ → ℝ) : Prop where
  start : θ 0 = s
  best : ∀ j, dist (Samples Y T (j+1)) (Φ (θ (j+1))) = distZero (Samples Y T (j+1)) Φ
  step : ∀ j, |θ (j+1)-θ j-T| ≤ L*dist (Samples Y T (j+1)) (Φ (θ j+T))

theorem Rephase.choose (h : Rephase L Φ) (T s : ℝ) (Y : ℝ → X d) :
    ∃ θ, Nearest T L s Y Φ θ := by
  choose pick hp hq using h
  let g := fun j : ℕ => fun t => pick (Samples Y T (j+1)) (t+T)
  let θ : ℕ → ℝ := Nat.rec s g
  refine ⟨θ,rfl,fun j => hp _ _,fun j => ?_⟩
  rw [sub_sub]
  exact hq _ _

def Discrete (ν γ T C δ : ℝ) (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∀ s : ℝ, ∀ p : X d, dist p (Φ s) ≤ δ → ∀ j : ℕ,
    distZero (Samples (U (base p)) T j) Φ ≤ C*envelope ν γ (j*T) p (Φ s)

namespace Nearest
variable (h : Nearest T L s Y Φ θ)
include h

theorem at_step (hν : 0 < ν) (hc : 1 ≤ C)
    (hs : ∀ j : ℕ, distZero (Samples Y T j) Φ ≤ C*envelope ν γ (j*T) (Y 0) (Φ s))
    (j : ℕ) : dist (Samples Y T j) (Φ (θ j)) ≤ C*envelope ν γ (j*T) (Y 0) (Φ s) := by
  cases j with
  | zero =>
    rw [h.start,Samples,Nat.cast_zero,zero_mul,envelope_initial hν.le]
    exact le_mul_of_one_le_left dist_nonneg hc
  | succ i =>
    rw [h.best i]
    exact hs _

theorem change (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y) (hl : 0 < L)
    {j : ℕ} (hj : dist (Samples Y T j) (Φ (θ j)) ≤ ρ) :
    |θ (j+1)-θ j-T| ≤ L*K*dist (Samples Y T j) (Φ (θ j)) := by
  have hh := f.localDist _ _ hj T (right_mem_Icc.mpr f.span.le)
  rw [hy.next f.span j] at hh
  rw [mul_assoc]
  exact (h.step j).trans (mul_le_mul_of_nonneg_left hh hl.le)

theorem charge_bound (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y) (hl : 0 < L)
    {j : ℕ} (hj : dist (Samples Y T j) (Φ (θ j)) ≤ ρ) :
    charge Y Φ T θ j ≤ (1+L*K)*dist (Samples Y T j) (Φ (θ j)) := by
  rw [charge,add_mul,one_mul]
  exact add_le_add le_rfl (h.change f hy hl hj)

end Nearest

end Attract

end PeriodicFronts
