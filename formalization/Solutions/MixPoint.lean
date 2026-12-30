module
public import Solutions.MixEnergyDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The weighted supremum and center value in the prescribed norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem point_weight (ha : 0 ≤ α) (hx : x ∈ levels) :
    (1-x)^α * power α x ≤ 1 := by
  have hi := B_pos (levels_open hx)
  rw [power,Real.rpow_neg hi.le,← div_eq_mul_inv,div_le_one (Real.rpow_pos_of_pos hi α)]
  refine Real.rpow_le_rpow (sub_nonneg.mpr hx.2.le) ?_ ha
  rw [Green.B_split]
  exact le_mul_of_one_le_right (sub_nonneg.mpr hx.2.le) (le_add_of_nonneg_right hx.1)

namespace Scales
variable (D : Scales k K)

def point (R : Envelope α k K) := D.threshold R*(1+R.δ)

theorem point_pos (R : Envelope α k K) : 0 < D.point R :=
  mul_pos (D.threshold_pos R) (add_pos zero_lt_one R.small)

theorem point_le (R : Envelope α k K) (F : Flow α k K l r)
    (ht : t ∈ Icc l r) (hx : x ∈ levels) :
    clock R.γ l t * levelSup α (F.g t) x ≤ D.point R*F.budget R.γ t := by
  have hp := (mul_le_mul_of_nonneg_left (D.abs_Q (F.g t) x) (clock_pos R.γ l t).le).trans
    (D.amplitude R F ht hx)
  have hi := weight_pos α hx
  have hh : (1-x)^α*(1+R.δ*power α x) ≤ 1+R.δ := by
    have hu : (1-x)^α ≤ 1 := by
      exact (Real.rpow_le_rpow (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1) R.low.le).trans_eq
        (Real.one_rpow _)
    linarith only [hu,mul_le_mul_of_nonneg_left (point_weight R.low.le hx) R.small.le]
  change clock R.γ l t * ((1-x)^α * |density (F.g t) x|) ≤ _
  rw [mul_left_comm,point]
  linarith only [mul_le_mul_of_nonneg_left hp hi.le,
    mul_le_mul_of_nonneg_left hh (mul_nonneg (D.threshold_pos R).le (F.budget_nonneg R.γ ht))]

theorem sup_le (R : Envelope α k K) (F : Flow α k K l r) (ht : t ∈ Icc l r) :
    clock R.γ l t * sSup (levelSup α (F.g t) '' levels) ≤ D.point R*F.budget R.γ t := by
  rw [mul_comm,← le_div_iff₀ (clock_pos R.γ l t)]
  refine csSup_le ⟨_,mem_image_of_mem _ zero_level⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [le_div_iff₀ (clock_pos R.γ l t),mul_comm]
  exact D.point_le R F ht hx

theorem trace_le (R : Envelope α k K) (F : Flow α k K l r) (ht : t ∈ F.regular) :
    clock R.γ l t * |F.V t 0| ≤ K*D.point R*F.budget R.γ t := by
  have hh := D.point_le R F (F.incl ht) zero_level
  rw [levelSup,sub_zero,Real.one_rpow,one_mul] at hh
  have hv := F.center_le ht
  unfold density at hv
  linarith only [mul_le_mul_of_nonneg_left hh D.K_pos.le,
    mul_le_mul_of_nonneg_left hv (clock_pos R.γ l t).le]

end Scales

end Mix

end PeriodicFronts
