module
public import Solutions.LevelInvariant
public import ProofInterfaces.Averaging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating both endpoint atoms and the decreasing positive part of the level kernel
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace LevelTransition

variable {Q P : ℝ → ℝ → ℝ} {C r : ℝ} {u v : ℝ → ℝ}

theorem Invariant.drop_bound (hv : Invariant Q v) (h : Rows Q 1 C)
    (hP : ∀ z ∈ levels, AntitoneOn (P z) levels)
    (hr : ∀ z ∈ levels, ∀ x ∈ levels, (3:ℝ)/5*P z x ≤ Q z x ∧ Q z x ≤ P z x)
    (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) : v y ≤ 5/3*v x := by
  refine hv.ratio h (fun z hz => ?_) hy hx
  linarith only [(hr z hz y hy).2,hP z hz hx hy hxy,(hr z hz x hx).1]

/-- Keeping both atoms in a single lower bound matters when the two
reference locations coalesce. The same invariant law averages L and H. -/
theorem Invariant.two_atoms (hv : Invariant Q v) (h : Rows Q 1 C)
    {L H : ℝ → ℝ} {a b z w : ℝ}
    (hL : IntegrableOn (fun t => v t * L t) levels)
    (hH : IntegrableOn (fun t => v t * H t) levels)
    (hk : ∀ t ∈ levels, ∀ x ∈ levels,
      a*L t*Plan.K z x + b*H t*Plan.K w x ≤ Q t x)
    (hx : x ∈ levels) :
    a*(∫ t in levels, v t*L t)*Plan.K z x +
      b*(∫ t in levels, v t*H t)*Plan.K w x ≤ v x := by
  rw [← hv.fixed x hx,← integral_const_mul,← integral_mul_const,
    ← integral_const_mul,← integral_mul_const]
  have hi := (hL.const_mul a).mul_const (Plan.K z x)
  have hj := (hH.const_mul b).mul_const (Plan.K w x)
  rw [← integral_add hi hj]
  refine setIntegral_mono_on (hi.add hj) (h.at_level hv.prob.1 hx)
    measurableSet_Ico (fun t ht => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk t ht x hx) (hv.prob.2.1 t ht))
  exact le_of_eq (by ring)

end LevelTransition
end PeriodicFronts
