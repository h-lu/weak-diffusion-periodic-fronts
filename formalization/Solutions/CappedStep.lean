module
public import Solutions.CappedFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The full-period inequality after changing the comparison phase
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

def charge (Y Φ : ℝ → X d) (T : ℝ) (θ : ℕ → ℝ) (j : ℕ) :=
  dist (Samples Y T j) (Φ (θ j)) + |θ (j+1)-θ j-T|

theorem Tracked.charge_le (h : Tracked ν γ T C Y Φ θ q) (ht : 0 < T) (j : ℕ) :
    charge Y Φ T θ j ≤ 2*C * envelope ν γ (j*T) (Y 0) q := by
  unfold charge Samples
  linarith only [h.sampled ht j,h.step j]

def NearTimes (T ρ : ℝ) (Y Φ : ℝ → X d) (θ : ℕ → ℝ) :=
  ∀ j : ℕ, dist (Samples Y T j) (Φ (θ j)) ≤ ρ

theorem Tracked.near (h : Tracked ν γ T C Y Φ θ q) (ht : 0 < T)
    (hc : 0 < C) (hν : 0 < ν) (hg : 0 < γ) (hp : C*dist (Y 0) q ≤ ρ) :
    NearTimes T ρ Y Φ θ := by
  intro j
  exact (h.sampled ht j).trans ((mul_le_mul_of_nonneg_left
    (envelope_le_dist hν hg _ _ (mul_nonneg (Nat.cast_nonneg j) ht.le)) hc.le).trans hp)

namespace Flight
variable (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y) (hn : NearTimes T ρ Y Φ θ)
include f hy hn

theorem turn (j : ℕ) (r : ℝ) :
    gapAt ν r (Samples Y T (j+1)) (Φ (θ (j+1))) ≤
      gapAt ν (r+κ) (Samples Y T j) (Φ (θ j)) + exp (-r)*(K*charge Y Φ T θ j) := by
  have hh := f.full _ _ (hn j) r
  rw [hy.next f.span j] at hh
  have hp := f.pace (θ j+T) (θ (j+1)) r
  rw [abs_sub_comm,← sub_sub] at hp
  refine (gapAt_triangle _ _ _ _ _).trans ((add_le_add hh hp).trans_eq ?_)
  rw [add_assoc,← mul_add,← mul_add,charge]

theorem subinterval (j : ℕ) (ha : a ∈ Icc (0:ℝ) T) (r : ℝ) :
    gapAt ν r (Y (j*T+a)) (Φ (θ j+a)) ≤
      gapAt ν (r-K) (Samples Y T j) (Φ (θ j)) +
        exp (-r)*(K*dist (Samples Y T j) (Φ (θ j))) := by
  have hh := f.part _ _ (hn j) a ha r
  rwa [hy.sample f.span j ha.1] at hh

end Flight

end Attract

end PeriodicFronts
