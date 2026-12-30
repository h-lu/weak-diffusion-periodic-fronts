module
public import Solutions.TraceInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact mass of a clipped linear weight on any exterior segment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def tail (l Y : ℝ) := if Y ≤ l then Y^2/(2*l) else Y-l/2

def portion (l y : ℝ) := ∫ x in (0:ℝ)..y, cutWeight l x

theorem tail_quadratic (h : t ≤ l) : tail l t = t^2/(2*l) := by simp [tail,h]

theorem tail_linear (hl : 0 < l) (h : l ≤ t) : tail l t = t-l/2 := by
  rcases h.eq_or_lt with rfl|he
  · rw [tail_quadratic le_rfl]
    field_simp
    ring
  simp [tail,not_le.mpr he]

theorem cut_anti (hx : x ≤ 1) (hl : 0 < l) (hu : l ≤ u) :
    cutWeight u x ≤ cutWeight l x :=
  min_le_min le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr hx) hl hu)

theorem triangle (hl : 0 < l) (hy : y ≤ 1) (ht : 1-y ≤ l) :
    (∫ x in y..1, cutWeight l x) = (1-y)^2/(2*l) := by
  have he : EqOn (cutWeight l) (fun x => (1-x)/l) (uIcc y 1) := by
    rw [uIcc_of_le hy]
    exact fun _ hx => cut_right hl (by linarith only [ht,hx.1])
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,
    smul_eq_mul]
  ring

theorem cut_tail (hl : 0 < l) (hy : y ≤ 1) :
    (∫ x in y..1, cutWeight l x) = tail l (1-y) := by
  rcases le_total (1-y) l with he|he
  · rw [tail_quadratic he,triangle hl hy he]
  have hi : EqOn (cutWeight l) (fun _ => (1:ℝ)) (uIcc y (1-l)) := by
    rw [uIcc_of_le (show y ≤ 1-l by linarith only [he])]
    exact fun _ hx => cut_left hl hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cutWeight_cont l).intervalIntegrable y (1-l)) ((cutWeight_cont l).intervalIntegrable _ _),
    triangle hl (by linarith only [hl]) (by linarith),tail_linear hl he,
    intervalIntegral.integral_congr hi,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem total (hl : l ∈ Ioc (0:ℝ) 1) : portion l 1 = 1-l/2 := by
  rw [portion,cut_tail hl.1 zero_le_one,sub_zero,tail_linear hl.1 hl.2]

theorem portion_eq (hl : l ∈ Ioc (0:ℝ) 1) (hy : y ≤ 1) :
    portion l y = 1-l/2 - tail l (1-y) := by
  rw [← total hl,← cut_tail hl.1 hy,eq_sub_iff_add_eq]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((cutWeight_cont l).intervalIntegrable _ _) ((cutWeight_cont l).intervalIntegrable _ _)

theorem tail_nonneg (hl : 0 < l) (ht : 0 ≤ t) : 0 ≤ tail l t := by
  rcases le_total t l with he|he
  · rw [tail_quadratic he]
    positivity
  rw [tail_linear hl he]
  linarith only [ht,he]

end CutCost

end PeriodicFronts
