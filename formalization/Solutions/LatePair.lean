module
public import Solutions.LateColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive pairing of the extrapolated observation with all earlier observations
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

def joint (z x y : ℝ) := mix (3/2) (probe z x) (-(1/2)) (probe z y)

theorem pair_upper (hz : z ∈ levels) (hp : 0 < z) (hy : y ∈ Icc 0 z)
    (hv : v ∈ Icc 0 z) :
    pair z y v ≤ firstCol z y * ((distance z - firstCol z v)/distance z) + tailLog z v := by
  rw [pair_full hz hp hy hv,sub_div,div_self (dist_pos hz hp).ne']
  rw [mul_sub,mul_one,← mul_div_assoc]
  unfold firstCol
  linarith only [min_le_left (distance y) (distance v)]

theorem positive (hz : z ∈ levels) (hp : 0 < z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hv : v ∈ Icc 0 z)
    (hxy : x ≤ y) (hxv : x ≤ v) (hd : distance y-distance x ≤ 713/1000) :
    0 ≤ gram z (joint z x y) (probe z v) := by
  have hi := mul_le_mul_of_nonneg_right (col_ratio hz hx hy hxy hd)
    (div_nonneg (sub_nonneg.mpr (col_le hz hv)) (dist_pos hz hp).le)
  rw [joint,gram_mix hz]
  change 0 ≤ 3/2*pair z x v + -(1/2)*pair z y v
  rw [pair_factor hz hp hx hv hxv]
  linarith only [hi,pair_upper hz hp hy hv,TraceCost.tail_nonneg hv]

theorem paired_loss (hz : z ∈ levels) (hp : 0 < z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hxy : x ≤ y) :
    diag z x - pair z x y ≤ distance y-distance x := by
  rw [diag_eq hz hp hx,pair_eq hz hp hx hy hxy]
  have hi := (col_mono z (shorter hz hx) (shorter hz hy) hxy)
  have ht := mul_le_mul_of_nonneg_right (col_le hz hx) (sub_nonneg.mpr hi)
  have hu : firstCol z x * firstCol z y / distance z - firstCol z x ^ 2 / distance z ≤
      firstCol z y-firstCol z x := by
    rw [← sub_div,div_le_iff₀ (dist_pos hz hp)]
    linarith only [ht]
  unfold firstCol at *
  linarith only [hu]

theorem size (hz : z ∈ levels) (hp : 0 < z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hxy : x ≤ y) :
    gram z (joint z x y) (joint z x y) ≤ diag z x + 5/4*(distance y-distance x) := by
  have he := separation_bound hz hp hy hx
  rw [abs_of_nonneg (sub_nonneg.mpr (Reset.distance_inc.monotoneOn
    (shorter hz hx) (shorter hz hy) hxy)),TraceCost.separation,stepTest,gram_square hz,
    gram_comm z (probe z y) (probe z x)] at he
  have hi := paired_loss hz hp hx hy hxy
  rw [joint,gram_square hz]
  unfold diag pair at *
  linarith only [hi,he]

end LateTrace

end PeriodicFronts
