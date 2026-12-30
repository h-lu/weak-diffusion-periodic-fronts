module
public import Solutions.MixMassRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorbing the boundary and smoothing terms at a high contact
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

variable (R : Envelope α k K) (D₀ : Scales k K) (F : Flow α k K l r)

def factor := max 1 (4*K*D₀.point R/R.γ)

def buffer (l r : ℝ) := max 1 (21*K*clock R.γ l r/R.γ)

theorem factor_one : 1 ≤ factor R D₀ := le_max_left _ _

theorem factor_pos : 0 < factor R D₀ := zero_lt_one.trans_le (factor_one R D₀)

theorem buffer_one (l r : ℝ) : 1 ≤ buffer R l r := le_max_left _ _

theorem buffer_pos (l r : ℝ) : 0 < buffer R l r := zero_lt_one.trans_le (buffer_one R l r)

theorem factor_ge : 4*K*D₀.point R ≤ factor R D₀*R.γ :=
  (div_le_iff₀ R.decay).mp (le_max_right _ _)

theorem buffer_ge (l r : ℝ) : 21*K*clock R.γ l r ≤ buffer R l r*R.γ :=
  (div_le_iff₀ R.decay).mp (le_max_right _ _)

theorem amount_high (he : 0 < e) (ht : t ∈ F.regular) (hb : b ∈ levels)
    (hh : factor R D₀*F.budget R.γ t+buffer R l r*e < clock R.γ l t*amount F e b t) :
    R.γ*amount F e b t+total α b (speed F e t) < forcing F b t := by
  have hp := F.budget_nonneg R.γ (F.incl ht)
  have hu := mul_le_mul_of_nonneg_right (factor_ge R D₀) hp
  have hv := mul_le_mul_of_nonneg_right (buffer_ge R l r) he.le
  have hz := ((add_nonneg (mul_nonneg (factor_pos R D₀).le hp)
    (mul_nonneg (buffer_pos R l r).le he.le))).trans_lt hh
  apply (mul_lt_mul_iff_right₀ (clock_pos R.γ l t)).mp
  linarith only [hu,hv,weighted_rate R D₀ F he ht hb,
    mul_lt_mul_of_pos_left hh R.decay,mul_pos R.decay hz]

theorem source_cost (hb : b ∈ levels) (ht : t ∈ F.regular) :
    forcing F b t ≤ factor R D₀*F.J t :=
  (forcing_le F hb ht).trans (le_mul_of_one_le_left (F.J_nonneg (F.incl ht)) (factor_one R D₀))

theorem start_cost (he : 0 < e) (hb : b ∈ levels) :
    amount F e b l ≤ factor R D₀*levelSize α (F.g l)+buffer R l r*e :=
  (soften R.low.le he hb (F.slice (left_mem_Icc.mpr F.interval.le))).trans
    (add_le_add (le_mul_of_one_le_left F.initial_nonneg (factor_one R D₀))
      (le_mul_of_one_le_left he.le (buffer_one R l r)))

end Kato

end Mix

end PeriodicFronts
