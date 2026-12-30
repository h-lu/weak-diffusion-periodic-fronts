module
public import Solutions.TraceProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The positive kernel and its elementary envelopes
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

theorem tail_nonneg (hx : x ∈ Icc 0 z) : 0 ≤ tailLog z x :=
  sub_nonneg.mpr (Real.log_le_log (by linarith only [hx.1]) (add_le_add_right hx.2 _))

theorem col_nonneg (hz : z ∈ levels) (hx : x ∈ Icc 0 z) : 0 ≤ firstCol z x :=
  add_nonneg (Reset.distance_nonneg (shorter hz hx)) (tail_nonneg hx)

theorem col_log (z : ℝ) (hx : x ∈ levels) :
    firstCol z x = log (1+z) - log (B x)/2 := by
  rw [firstCol,tailLog,Reset.distance_log hx,B_split,Real.log_mul
    (sub_pos.mpr hx.2).ne' (by linarith only [hx.1])]
  ring

theorem col_mono (z : ℝ) : MonotoneOn (firstCol z) levels := by
  intro x hx y hy h
  rw [col_log z hx,col_log z hy]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (Real.log_le_log (B_pos (levels_open hy)) (B_anti hx hy h)) (by norm_num)) _

theorem col_le (hz : z ∈ levels) (hx : x ∈ Icc 0 z) : firstCol z x ≤ distance z :=
  (col_mono z (shorter hz hx) hz hx.2).trans_eq (col_last _)

theorem pair_factor (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z)
    (hy : y ∈ Icc 0 z) (h : x ≤ y) :
    pair z x y = firstCol z x * ((distance z - firstCol z y)/distance z) + tailLog z y := by
  rw [pair_eq hz hp hx hy h,sub_div,div_self (dist_pos hz hp).ne']
  ring

theorem pair_nonneg (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z)
    (hy : y ∈ Icc 0 z) : 0 ≤ pair z x y := by
  wlog h : x ≤ y generalizing x y
  · rw [pair_comm]
    exact this hy hx (le_of_not_ge h)
  rw [pair_factor hz hp hx hy h]
  exact add_nonneg (mul_nonneg (col_nonneg hz hx)
    (div_nonneg (sub_nonneg.mpr (col_le hz hy)) (dist_pos hz hp).le)) (tail_nonneg hy)

theorem diag_upper (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) :
    diag z x ≤ distance x + 2*tailLog z x := by
  rw [diag_eq hz hp hx]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (dist_pos hz hp).le)

theorem diag_near_end (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) :
    diag z x ≤ distance z - distance x := by
  rw [diag_eq hz hp hx]
  have hs := sq_nonneg (distance z-firstCol z x)
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (dist_pos hz hp)]
  unfold firstCol at *
  linarith only [hs]

end TraceCost

end PeriodicFronts
