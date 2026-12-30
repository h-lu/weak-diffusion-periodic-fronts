module
public import Solutions.LateAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pairing with arbitrary interior positions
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

theorem joint_nonneg (hz : z ∈ levels) (hp : 0 < z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hv : v ∈ Icc 0 z)
    (hxy : x ≤ y) (hd : distance y-distance x ≤ 713/1000) :
    0 ≤ gram z (joint z x y) (probe z v) := by
  rcases le_total x v with hxv|hvx
  · exact positive hz hp hx hy hv hxy hxv hd
  have hh : pair z y v ≤ pair z x v := by
    rw [TraceCost.pair_comm z y,TraceCost.pair_comm z x,pair_factor hz hp hv hy (hvx.trans hxy),
      pair_factor hz hp hv hx hvx]
    refine add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_sub_left (col_mono z (shorter hz hx) (shorter hz hy) hxy) _)
      (dist_pos hz hp).le) (col_nonneg hz hv)) ?_
    exact sub_le_sub_left (Real.log_le_log (add_pos_of_pos_of_nonneg one_pos hx.1)
      (add_le_add_right hxy _)) _
  rw [joint,gram_mix hz]
  change 0 ≤ 3/2*pair z x v + -(1/2)*pair z y v
  linarith only [pair_nonneg hz hp hx hv,hh]

theorem opposed (hU : Smooth U) (hz : z ∈ levels) (hp : 0 < z) (h₀ : U z = 0)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hv : v ∈ Icc 0 z)
    (hxy : x ≤ y) (hd : distance y-distance x ≤ 713/1000)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*U x - b*U v + a/2*(U x-U y))^2 ≤
      TraceCost.cost U z*(a^2*(diag z x+5/4*(distance y-distance x))+b^2*diag z v) := by
  have he := read_square hU hz (mix a (joint z x y) (-b) (probe z v))
  rw [read_mix hU hz,gram_square hz,read_probe hU hz h₀ hv,neg_sq] at he
  have ht : read z U (joint z x y) = 3/2*U x + -(1/2)*U y := by
    rw [joint,read_mix hU hz,read_probe hU hz h₀ hx,read_probe hU hz h₀ hy]
  rw [ht,show a*(3/2*U x + -(1/2)*U y)+ -b*U v = a*U x-b*U v+a/2*(U x-U y) by ring] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (cost_nonneg _ hz))
  have hi := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le ha) (neg_nonpos.mpr hb))
      (joint_nonneg hz hp hx hy hv hxy hd)
  exact (add_le_of_nonpos_right hi).trans (mul_le_mul_of_nonneg_left
    (size hz hp hx hy hxy) (sq_nonneg _))

end LateTrace

end PeriodicFronts
