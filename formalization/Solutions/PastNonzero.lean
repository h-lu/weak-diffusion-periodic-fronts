module
public import Solutions.PastTerminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The limiting history cannot be a constant time tangent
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

theorem restarts (B : Batch d) (hε : 0 < ε) (hη : 0 < η) (ht : 0 < T) (b : ℝ) :
    ((B.family T hε hη).adjust b).Restart (evolveX hε hη) T := by
  intro τ hτ
  filter_upwards [horizon_le (eventually_ge_atTop 1)] with i hi
  have ha : T ≤ i*T := le_mul_of_one_le_left ht.le (by exact_mod_cast hi)
  exact fun _ hr => family_follow B hε hη
    (by linarith only [ha,hτ.2] : 0 ≤ i*T + -τ) hr.1

theorem Legal.nonzero (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (hc : RegularPeriodic ε η Φ)
    (c : ProfileControl ε ν H K Φ n) (b : ℝ) :
    ¬ Tangential ε B.center (electric Φ) n ((B.family T hε hη).linear Φ n) b := by
  intro ht
  have hp := h.valid hf hc c
  have ha := hp.adjust hf b
  have hv := fun {t : ℝ} (hu : t ≤ 0) => hp.corrected ha hε hη hc c.rep c.smooth ht hu
  have hh : ∀ t ∈ Icc (-T) 0, ((B.family T hε hη).adjust b).TightAt Φ ν t := by
    intro t hu
    apply h.retight (j := 1) hf _ b
    rw [Nat.cast_one,one_mul]
    constructor <;> linarith only [hu.1,hu.2]
  obtain ⟨i,hi⟩ := (ha.small_last hε hη hc c hf.pos hf.span (hv (t := 0) le_rfl).1
    (fun t hy => (hv hy).2.2) hh (restarts B hε hη hf.span b)).exists
  exact hi.not_ge (h.terminal hf.span i _)

end Batch

end PastFlow

end Attract

end PeriodicFronts
