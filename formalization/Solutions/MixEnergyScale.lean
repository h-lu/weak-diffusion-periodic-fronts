module
public import Solutions.MixPotentialDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Constants of the quadratic estimate independent of the time span
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

def loss (k K : ℝ) := 17*K + 4*K^2/k + 5

structure Scales (k K : ℝ) where
  L : ℝ
  N : ℝ
  pos : 0 < k
  order : k ≤ K
  first : 1 ≤ L
  second : 1 ≤ N
  absorb_Q : loss k K ≤ k*N
  absorb_F : loss k K*N + (5*N*K)^2 ≤ k*L

theorem loss_pos (hk : 0 < k) (hK : 0 < K) : 0 < loss k K := by
  unfold loss
  positivity

theorem scales_exist (hk : 0 < k) (ho : k ≤ K) : Nonempty (Scales k K) := by
  let N := max 1 (loss k K/k)
  let L := max 1 ((loss k K*N + (5*N*K)^2)/k)
  refine ⟨⟨L,N,hk,ho,le_max_left _ _,le_max_left _ _,?_,?_⟩⟩
  · rw [mul_comm k]
    exact (div_le_iff₀ hk).mp (le_max_right _ _)
  rw [mul_comm k]
  exact (div_le_iff₀ hk).mp (le_max_right _ _)

namespace Scales
variable (D : Scales k K)

def penalty := 4*D.L*K + (D.L*K)^2 + loss k K*D.L

def factor := 8*D.L + 2*D.N + 2

theorem L_pos : 0 < D.L := zero_lt_one.trans_le D.first
theorem N_pos : 0 < D.N := zero_lt_one.trans_le D.second

include D in
theorem K_pos : 0 < K := D.pos.trans_le D.order

theorem penalty_pos : 0 < D.penalty := by
  have hu := D.L_pos
  have hv := D.K_pos
  have hh := loss_pos D.pos D.K_pos
  unfold penalty
  positivity

theorem factor_pos : 0 < D.factor := by
  have hu := D.L_pos
  have hv := D.N_pos
  unfold factor
  positivity

def threshold (R : Envelope α k K) :=
  max (D.factor/R.δ) (D.penalty*(2*(8/R.δ)))

theorem threshold_pos (R : Envelope α k K) : 0 < D.threshold R :=
  (div_pos D.factor_pos R.small).trans_le (le_max_left _ _)

theorem threshold_lower (R : Envelope α k K) : D.factor/R.δ ≤ D.threshold R :=
  le_max_left _ _

theorem threshold_high (R : Envelope α k K) : D.penalty*(2*(8/R.δ)) ≤ D.threshold R :=
  le_max_right _ _

end Scales

end Mix

end PeriodicFronts
