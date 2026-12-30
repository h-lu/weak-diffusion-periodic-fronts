module
public import Solutions.TracePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact Gram matrix of unprojected evaluations in logarithmic coordinates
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

def tailLog (z x : ℝ) := log (1+z) - log (1+x)

def firstCol (z x : ℝ) := distance x + tailLog z x

theorem log_rate (ht : t ∈ levels) : HasDerivAt (fun x => log (1+x)) (1/(1+t)) t :=
  ((hasDerivAt_id' t).const_add 1).log (by linarith only [ht.1])

theorem gram_left (hx : x ∈ levels) (h : x ≤ y) :
    (∫ t in (0:ℝ)..x, summand (point x) (point y) t) = distance x := by
  refine Eq.trans (integrate (U := distance) hx.1 (gram_int _ _ le_rfl hx hx.1)
    (fun _ ht => (distance_rate (shorter hx ht)).continuousAt) ?_) (by simp [distance,anchored])
  intro t ht
  have hv := shorter hx (Ioo_subset_Icc_self ht)
  refine (distance_rate hv).congr_deriv ?_
  have hp := B_pos (levels_open hv)
  simp [summand,point,ht.2.le,ht.2.le.trans h]
  field_simp
  unfold B
  ring

theorem gram_middle (hx : x ∈ levels) (hy : y ∈ levels) (h : x ≤ y) :
    (∫ t in x..y, summand (point x) (point y) t) = tailLog y x := by
  have hi := (Icc_subset_Icc hx.1 (le_refl y)).trans (shorter hy)
  refine integrate (U := fun t => log (1+t)) h (gram_int _ _ hx.1 hy h)
    (fun _ ht => (log_rate (hi ht)).continuousAt) ?_
  intro t ht
  have hv := hi (Ioo_subset_Icc_self ht)
  refine (log_rate hv).congr_deriv ?_
  have hp := B_pos (levels_open hv)
  have hu : 0 < 1+t := by linarith only [hv.1]
  simp [summand,point,not_le.mpr ht.1,ht.2.le]
  field_simp
  unfold B
  ring

theorem gram_right (hz : z ∈ levels) (hy : y ∈ Icc 0 z) (h : x ≤ y) :
    (∫ t in y..z, summand (point x) (point y) t) = 2 * tailLog z y := by
  have hi := (Icc_subset_Icc hy.1 (le_refl z)).trans (shorter hz)
  rw [tailLog,mul_sub]
  refine integrate (U := fun t => 2*log (1+t)) hy.2 (gram_int _ _ hy.1 hz hy.2)
    (fun _ ht => ((log_rate (hi ht)).const_mul _).continuousAt) ?_
  intro t ht
  have hv := hi (Ioo_subset_Icc_self ht)
  refine ((log_rate hv).const_mul _).congr_deriv ?_
  have hp := B_pos (levels_open hv)
  have hu : 0 < 1+t := by linarith only [hv.1]
  simp [summand,point,not_le.mpr ht.1,not_le.mpr (h.trans_lt ht.1)]
  field_simp
  unfold B
  ring

theorem gram_point (hz : z ∈ levels) (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (h : x ≤ y) :
    gram z (point x) (point y) = firstCol z x + tailLog z y := by
  have hu := shorter hz hx
  have hv := shorter hz hy
  rw [gram,← intervalIntegral.integral_add_adjacent_intervals
    (gram_int _ _ le_rfl hv hy.1) (gram_int _ _ hy.1 hz hy.2),
    ← intervalIntegral.integral_add_adjacent_intervals
    (gram_int _ _ le_rfl hu hx.1) (gram_int _ _ hx.1 hv h),
    gram_left hu h,gram_middle hu hv h,gram_right hz hy h]
  unfold firstCol tailLog
  ring

end TraceCost

end PeriodicFronts
