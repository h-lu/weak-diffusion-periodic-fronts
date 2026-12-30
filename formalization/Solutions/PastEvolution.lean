module
public import Solutions.PastBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Restarting a long physical solution at every past sample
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

def family (B : Batch d) (T : ℝ) (hε : 0 < ε) (hη : 0 < η) : Family d where
  Y i := translates (evolveX hε hη (base ((B.chain i).state i))) (i*T)
  u i := Family.refN (evolveN hε hη (base ((B.chain i).state i))) (i*T)
  a := B.amp
  phase := B.phase
  center := B.center

variable {hε : 0 < ε} {hη : 0 < η}

theorem Legal.restart (h : B.Legal ν T M (evolveX hε hη) Φ)
    (ht : 0 < T) (hji : j ≤ i) (ha : 0 ≤ j*T+t) :
    (B.family T hε hη).Y i t =
      evolveX hε hη (base ((B.chain i).state j)) (j*T+t) := by
  let p := (B.chain i).state
  suffices ∀ k : ℕ, j ≤ k → k ≤ i → evolveX hε hη (base (p k)) (k*T+t) =
      evolveX hε hη (base (p j)) (j*T+t) from this i hji le_rfl
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ k hjk ih =>
    intro hki
    have hkt : 0 ≤ k*T+t := ha.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) ht.le) _)
    have he : evolveX hε hη (base (p (k+1))) T = p k := (h.laws i).step k hki
    rw [step_time,show (k:ℝ)*T+T+t = T+(k*T+t) by ring,
      ← follows (physical_flow d hε hη) (p (k+1)) T _ ht.le hkt,he,
      ih (Nat.le_of_succ_le hki)]

theorem Legal.terminal (h : B.Legal ν T M (evolveX hε hη) Φ)
    (ht : 0 < T) (i : ℕ) (s : ℝ) :
    B.amp i ≤ dist ((B.family T hε hη).Y i 0) (Φ s) := by
  rw [h.restart ht (Nat.zero_le i) (by simp), Nat.cast_zero, zero_mul, zero_add,
    evolveX_zero,amp,(h.laws i).terminal]
  exact distZero_le _ _ _

theorem family_slice (B : Batch d) (hε : 0 < ε) (hη : 0 < η) (ha : 0 < i*T+t) :
    Slice ε η ((B.family T hε hη).Y i) ((B.family T hε hη).u i) t :=
  (slice_evolve hε hη _ ha).translate

theorem family_follow (B : Batch d) (hε : 0 < ε) (hη : 0 < η) (ha : 0 ≤ i*T+t)
    (hs : 0 ≤ s) :
    evolveX hε hη (base ((B.family T hε hη).Y i t)) s = (B.family T hε hη).Y i (t+s) := by
  simpa only [family,translates,add_assoc] using
    follows (physical_flow d hε hη) ((B.chain i).state i) _ _ ha hs

end Batch

end PastFlow

end Attract

end PeriodicFronts
