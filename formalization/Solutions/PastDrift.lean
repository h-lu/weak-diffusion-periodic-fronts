module
public import Solutions.PastEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Accumulated phase errors and their simultaneous limits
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

def misfit (B : Batch d) (T : ℝ) (j i : ℕ) :=
  (B.chain i).phase j + j*T - (B.chain i).phase 0

def shift (B : Batch d) (T : ℝ) (j i : ℕ) := B.misfit T j i / B.amp i

def lag (B : Batch d) (T : ℝ) (j : ℕ) := limUnder horizon (B.shift T j)

theorem Legal.misfit (h : B.Legal ν T M U Φ) (hi : j ≤ i) :
    |B.misfit T j i| ≤ j*M*B.amp i := by
  induction j with
  | zero => simp [Batch.misfit]
  | succ j ih =>
    let p := (B.chain i).phase
    have he : B.misfit T (j+1) i = B.misfit T j i - (p j-p (j+1)-T) := by
      unfold Batch.misfit p
      rw [step_time]
      ring
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (ih (Nat.le_of_succ_le hi))
      ((h.laws i).drift j hi)).trans ?_)
    unfold amp
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem Legal.shift_limit (h : B.Legal ν T M U Φ) (j : ℕ) :
    Tendsto (B.shift T j) horizon (𝓝 (B.lag T j)) := by
  apply bounded_limit (C := j*M)
  filter_upwards [horizon_le (eventually_ge_atTop j)] with i hi
  rw [shift,abs_div,abs_of_pos (h.pos i),div_le_iff₀ (h.pos i)]
  exact h.misfit hi

theorem Legal.scale (h : B.Legal ν T M U Φ) (j i : ℕ) :
    B.amp i * B.shift T j i = B.misfit T j i :=
  mul_div_cancel₀ _ (h.pos i).ne'

theorem Legal.rephase (h : B.Legal ν T M U Φ) (j i : ℕ) (t : ℝ) :
    Φ ((B.chain i).phase j + (j*T+t)) =
      Φ (B.phase i + t + B.amp i * B.shift T j i) := by
  rw [h.scale,add_assoc (B.phase i)]
  change _ = translates Φ (B.phase i) _
  rw [← h.repr i]
  unfold translates Batch.misfit
  congr 1
  ring

theorem Legal.correct (h : B.Legal ν T M U Φ) (j i : ℕ) (t : ℝ) :
    Φ ((B.chain i).phase j + (j*T+t)) =
      Φ (B.phase i + t + B.misfit T j i) := by
  rw [h.rephase,h.scale]

end Batch

end PastFlow

end Attract

end PeriodicFronts
