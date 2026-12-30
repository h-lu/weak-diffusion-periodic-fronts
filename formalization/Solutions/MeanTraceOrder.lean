module
public import Solutions.MeanTraceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint domination of the derivative cost for a variable reference point
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

/-- The average of the spatial weight up to the moving point is nondecreasing. -/
def Ordered (S : Test) (z : ℝ) :=
  ∀ t ∈ Icc 0 z, ∀ u ∈ Icc t z, u*S.slope t ≥ t*S.slope u

def move (S : Test) (m x : ℝ) := mix 1 S (-m) (point x)

def signAt (S : Test) (m t : ℝ) := 2*S.slope t - 2*m*t + m

variable {S : Test}

theorem sign_order (hs : Ordered S z) (hm : 0 ≤ m)
    (ht : t ∈ Icc 0 z) (hu : u ∈ Icc t z) :
    t * signAt S m u ≤ u * signAt S m t := by
  unfold signAt
  linarith only [hs t ht u hu,mul_le_mul_of_nonneg_left hu.1 hm]

theorem slope_order (S : Test) (hm : 0 ≤ m) (hxy : x ≤ y) (t : ℝ)
    (ht : t ∈ Ioc x y → 0 ≤ signAt S m t) :
    (move S m y).slope t ^ 2 ≤ (move S m x).slope t ^ 2 := by
  simp only [move,mix,point]
  by_cases hx : t ≤ x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
  rw [if_neg hx]
  split_ifs with hy
  · have hi := ht ⟨lt_of_not_ge hx,hy⟩
    unfold signAt at hi
    linarith only [mul_nonneg hm hi]
  exact le_rfl

theorem slope_reverse (S : Test) (hm : 0 ≤ m) (hxy : x ≤ y) (t : ℝ)
    (ht : t ∈ Ioc x y → signAt S m t ≤ 0) :
    (move S m x).slope t ^ 2 ≤ (move S m y).slope t ^ 2 := by
  simp only [move,mix,point]
  by_cases hx : t ≤ x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
  rw [if_neg hx]
  split_ifs with hy
  · have hi := ht ⟨lt_of_not_ge hx,hy⟩
    unfold signAt at hi
    linarith only [mul_nonpos_of_nonneg_of_nonpos hm hi]
  exact le_rfl

end MeanTrace

end PeriodicFronts
