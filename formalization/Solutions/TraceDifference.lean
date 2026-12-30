module
public import Solutions.TraceReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differences of columns and the exact projected distance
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

def stepTest (z x y : ℝ) := mix 1 (probe z x) (-1) (probe z y)

def separation (z x y : ℝ) := gram z (stepTest z x y) (stepTest z x y)

theorem pair_full (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z)
    (hy : y ∈ Icc 0 z) :
    pair z x y = min (distance x) (distance y) + tailLog z x + tailLog z y -
      firstCol z x * firstCol z y / distance z := by
  rcases le_total x y with h|h
  · rw [min_eq_left (Reset.distance_inc.monotoneOn (shorter hz hx) (shorter hz hy) h)]
    exact pair_eq hz hp hx hy h
  rw [min_eq_right (Reset.distance_inc.monotoneOn (shorter hz hy) (shorter hz hx) h),
    pair_comm,pair_eq hz hp hy hx h]
  unfold firstCol
  ring

theorem sep_symm (hz : z ∈ levels) (x y : ℝ) : separation z x y = separation z y x := by
  unfold separation stepTest
  rw [gram_square hz,gram_square hz,gram_comm z (probe z y) (probe z x)]
  ring

theorem sep_eq (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z)
    (hy : y ∈ Icc 0 z) :
    separation z x y =
      |distance x - distance y| - (firstCol z x-firstCol z y)^2/distance z := by
  wlog h : x ≤ y generalizing x y
  · rw [sep_symm hz,abs_sub_comm,sub_sq_comm (firstCol z x)]
    exact this hy hx (le_of_not_ge h)
  have hi := Reset.distance_inc.monotoneOn (shorter hz hx) (shorter hz hy) h
  rw [separation,stepTest,gram_square hz,abs_of_nonpos (sub_nonpos.mpr hi)]
  change (1:ℝ)^2*diag z x + 2*1*(-1)*pair z x y + (-1:ℝ)^2*diag z y = _
  rw [diag_eq hz hp hx,diag_eq hz hp hy,pair_eq hz hp hx hy h]
  unfold firstCol
  ring

theorem separation_bound (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z)
    (hy : y ∈ Icc 0 z) : separation z x y ≤ |distance x-distance y| := by
  rw [sep_eq hz hp hx hy]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (dist_pos hz hp).le)

theorem separation_nonneg (hz : z ∈ levels) (x y : ℝ) : 0 ≤ separation z x y :=
  gram_nonneg hz _

theorem read_step {U : ℝ → ℝ} (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) :
    read z U (stepTest z x y) = U x - U y := by
  rw [stepTest,read_mix hu hz,read_probe hu hz he hx,read_probe hu hz he hy]
  ring

end TraceCost

end PeriodicFronts
