module
public import Solutions.PastOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The corrected family still has uniformly small mass outside a compact set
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

namespace Batch
variable {B : Batch d}

variable {hε : 0 < ε} {hη : 0 < η}

theorem Legal.adjust_gap (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (ht : j*T+t ∈ Icc 0 T) (b r : ℝ) :
    ∀ᶠ i in horizon, gapAt ν r ((B.family T hε hη).Y i t)
        (Φ (((B.family T hε hη).adjust b).phase i+t)) ≤
      (M*B.width i + (budget M V + V*|B.shift T j i-b|)*exp (-r))*B.amp i := by
  filter_upwards [h.envelope hf ht] with i hi
  have he := hf.pace (B.phase i+t+B.amp i*B.shift T j i)
    (((B.family T hε hη).adjust b).phase i+t) r
  have hz : B.phase i+t+B.amp i*B.shift T j i-(((B.family T hε hη).adjust b).phase i+t) =
      B.amp i*(B.shift T j i-b) := by
    simp only [Family.adjust,family]; ring
  rw [hz,abs_mul,abs_of_pos (h.pos i)] at he
  exact (gapAt_triangle _ _ _ _ _).trans ((add_le_add (hi r) he).trans
    (le_of_eq (by ring)))

theorem Legal.retight (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (ht : j*T+t ∈ Icc 0 T) (b : ℝ) :
    ((B.family T hε hη).adjust b).TightAt Φ ν t := by
  intro D hD
  have hl := tendsto_exp_atBot.const_mul (budget M V+V*|B.lag T j-b|)
  rw [mul_zero] at hl
  obtain ⟨r,hr⟩ := (hl.eventually_lt_const hD).exists
  have hh := (h.shrink.const_mul M).add ((((h.shift_limit j).sub_const b).abs.const_mul V
    |>.const_add (budget M V)).mul_const (exp (- -r)))
  rw [mul_zero,zero_add,neg_neg] at hh
  refine ⟨-r,?_⟩
  filter_upwards [h.adjust_gap hf ht b (-r),hh.eventually_lt_const hr] with i hi hu
  rw [neg_neg] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hu.le (h.pos i).le)

end Batch

end PastFlow

end Attract

end PeriodicFronts
