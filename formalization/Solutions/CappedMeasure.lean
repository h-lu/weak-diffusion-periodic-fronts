module
public import Solutions.CappedWeight
public import Solutions.PulseSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The bounded integral on admissible physical states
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

def bulk (ν r : ℝ) (p q : X d) :=
  ∫ z, cut ν r (z-d) * |deltaN p q z|

def gapAt (ν r : ℝ) (p q : X d) :=
  exp (-r) * hDist p q + bulk ν r p q

theorem density_gap (p q : X d) : Integrable (fun z => |deltaN p q z|) :=
  (difference_integrable (base p) (base q)).abs

theorem bulk_int (ν r : ℝ) (p q : X d) :
    Integrable (fun z => cut ν r (z-d) * |deltaN p q z|) := by
  have hh : Continuous (fun z => cut ν r (z-d)) :=
    (cut_cont ν r).comp (continuous_id'.sub continuous_const)
  refine (density_gap p q).bdd_mul (c := 1) hh.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (cut_pos _ _ _)]
  exact (cut_lt _ _ _).le

theorem bulk_nonneg (ν r : ℝ) (p q : X d) : 0 ≤ bulk ν r p q :=
  integral_nonneg fun _ => mul_nonneg (cut_pos _ _ _).le (abs_nonneg _)

theorem gapAt_nonneg (ν r : ℝ) (p q : X d) : 0 ≤ gapAt ν r p q :=
  add_nonneg (mul_nonneg (exp_pos _).le (hDist_nonneg _ _)) (bulk_nonneg _ _ _ _)

theorem gapAt_triangle (ν r : ℝ) (p q w : X d) :
    gapAt ν r p w ≤ gapAt ν r p q + gapAt ν r q w := by
  unfold gapAt bulk
  rw [add_add_add_comm,← mul_add,← integral_add (bulk_int _ _ _ _) (bulk_int _ _ _ _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (hDist_triangle p q w) (exp_pos _).le)
    (integral_mono (bulk_int _ _ _ _) ((bulk_int _ _ _ _).add (bulk_int _ _ _ _)) ?_)
  intro z
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (cut_pos _ _ _).le

theorem gapAt_le_envelope (hν : 0 ≤ ν) (γ t : ℝ) (p q : X d) :
    gapAt ν (γ*t) p q ≤ 2*envelope ν γ t p q := by
  unfold gapAt envelope bulk
  rw [mul_add,neg_mul,← integral_const_mul]
  refine add_le_add (le_mul_of_one_le_left
    (mul_nonneg (exp_pos _).le (hDist_nonneg _ _)) (by norm_num))
    (integral_mono (bulk_int _ _ _ _) ((tail_integrable _ _ _ p q).const_mul 2) ?_)
  intro z
  dsimp only [tail]
  rw [← mul_assoc,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    (le_min ((cut_lt _ _ _).le.trans (by norm_num)) (cut_le_exp hν _ _)) (abs_nonneg _)

end Attract

end PeriodicFronts
