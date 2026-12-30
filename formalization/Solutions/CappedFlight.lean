module
public import Solutions.CappedLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Estimates on a fixed physical time segment and their phase changes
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

/-- A physical estimate starting at any translate of the given orbit. -/
structure Flight (ν T κ K ρ : ℝ) (U : Evolution d) (Φ : ℝ → X d) : Prop where
  pos : 0 < ν
  span : 0 < T
  margin : 0 < κ
  constant : 0 < K
  radius : 0 < ρ
  pace : ∀ s t r, gapAt ν r (Φ s) (Φ t) ≤ exp (-r) * (K * |s-t|)
  localDist : ∀ (p : X d) t, dist p (Φ t) ≤ ρ →
    ∀ a ∈ Icc (0:ℝ) T, dist (U (base p) a) (Φ (t+a)) ≤ K*dist p (Φ t)
  part : ∀ (p : X d) t, dist p (Φ t) ≤ ρ →
    ∀ a ∈ Icc (0:ℝ) T, ∀ r, gapAt ν r (U (base p) a) (Φ (t+a)) ≤
      gapAt ν (r-K) p (Φ t) + exp (-r)*(K*dist p (Φ t))
  full : ∀ (p : X d) t, dist p (Φ t) ≤ ρ →
    ∀ r, gapAt ν r (U (base p) T) (Φ (t+T)) ≤
      gapAt ν (r+κ) p (Φ t) + exp (-r)*(K*dist p (Φ t))

def Samples (Y : ℝ → X d) (T : ℝ) (j : ℕ) := Y (j*T)

theorem step_time (T : ℝ) (j : ℕ) : ((j+1:ℕ):ℝ)*T = (j:ℝ)*T + T := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]

def Follows (U : Evolution d) (Y : ℝ → X d) :=
  ∀ t a : ℝ, 0 ≤ t → 0 ≤ a → U (base (Y t)) a = Y (t+a)

theorem follows (hf : Flow ε η U) (p : X d) : Follows U (U (base p)) := by
  intro t a ht ha
  rcases ht.eq_or_lt with h|h
  · rw [← h,((hf.1 (base p)).1.2.2 p rfl).1,zero_add]
  exact hf.2.2.2.1 _ t a h ha

theorem Follows.sample (h : Follows U Y) (ht : 0 < T) (j : ℕ) (ha : 0 ≤ a) :
    U (base (Samples Y T j)) a = Y (j*T+a) :=
  h _ _ (mul_nonneg (Nat.cast_nonneg _) ht.le) ha

theorem Follows.next (h : Follows U Y) (ht : 0 < T) (j : ℕ) :
    U (base (Samples Y T j)) T = Samples Y T (j+1) := by
  rw [h.sample ht j ht.le,Samples,step_time]

end Attract

end PeriodicFronts
