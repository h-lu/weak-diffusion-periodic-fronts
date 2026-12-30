module
public import Solutions.LateTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A weighted affine estimate on the positive derivative of the speed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

theorem affine (hw : Speed w) (hF : ContinuousOn F band) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc (0:ℝ) 1, 387/1000 ≤ t → F (level t) ≤ a+b*(1-t)) :
    late w F ≤ a*(239/1000)+b*(23/1000) := by
  obtain ⟨c,hc⟩ := exists_cut hw
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (mass_bounds hw).2 ha)
    (mul_le_mul_of_nonneg_left hc.moment_plus hb))
  have hi := on_segment ((plus_int hw).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1) from
      continuousOn_const.sub (continuousOn_id' _)) isCompact_Icc)
    le_rfl le_rfl zero_le_one
  have hj := on_segment (plus_int hw) le_rfl le_rfl zero_le_one
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hj.const_mul _) (hi.const_mul _)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (late_int hw hF)
    ((hj.const_mul _).add (hi.const_mul _)) (fun t ht => ?_)
  rcases lt_or_ge t (387/1000) with hh|hh
  · rw [plus_zero hw ⟨ht.1,hh⟩]
    simp
  linarith only [mul_le_mul_of_nonneg_right (h t (Ioo_subset_Icc_self ht) hh) (nPlus_nonneg w t)]

def supplement (w F : ℝ → ℝ) (c : ℝ) := F sHigh + localGap w F / Cubic.W w c

theorem edge_linear (hw : Speed w) (hc : Cut w c)
    (hF : ContinuousOn F band) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc (0:ℝ) 1, 387/1000 ≤ t → x*(F sHigh-F (level t)) ≤ a+b*(1-t)) :
    x*(supplement w F c - F sHigh)*Cubic.W w c ≤ a*(239/1000)+b*(23/1000) := by
  have hi := affine hw (F := fun s => x*(F sHigh-F s))
    (continuousOn_const.mul (continuousOn_const.sub hF)) ha hb h
  rw [supplement,add_sub_cancel_left,mul_assoc,div_mul_cancel₀ _ (by linarith only [hc.positive])]
  rw [late_scaled] at hi
  exact hi

end LateTrace

end PeriodicFronts
