module
public import Solutions.ReturnSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative time separation on a closed half-period window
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

theorem chord_pos (hf : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (ht : LeastPeriod Φ T) (ha : deriv (electric Φ) a ≠ 0) (hx : |x| ≤ T/2) :
    0 < chord Φ a x := by
  by_cases h : x = 0
  · rw [h,chord,add_zero,dslope_same,dist_self,add_zero]
    exact abs_pos.mpr ha
  exact add_pos_of_nonneg_of_pos (abs_nonneg _)
    (dist_pos.mpr (time_separated hf hp ht hx h _))

theorem chord_mul (hx : |x| ≤ T/2) (Φ : ℝ → X d) (a : ℝ) :
    |x| * chord Φ a x ≤ (1+T/2)*dist (Φ (a+x)) (Φ a) := by
  have hi := sub_smul_dslope (electric Φ) a (a+x)
  rw [add_sub_cancel_left,smul_eq_mul] at hi
  rw [chord,mul_add,add_mul,one_mul,← abs_mul,hi]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hx dist_nonneg)
  rw [dist_regular]
  exact (field_dist_le _ _).trans (le_add_of_nonneg_right dist_nonneg)

theorem inverse_chord (hf : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (ht : LeastPeriod Φ T) (ha : deriv (electric Φ) a ≠ 0) :
    ∃ m, 0 < m ∧ ∀ x : ℝ, |x| ≤ T/2 → |x| ≤ m*dist (Φ (a+x)) (Φ a) := by
  have hT := ht.1
  have hm : (0:ℝ) ∈ Icc (-(T/2)) (T/2) := abs_le.mp (by rw [abs_zero]; positivity)
  obtain ⟨b,hb,hl⟩ := isCompact_Icc.exists_isMinOn ⟨0,hm⟩
    (chord_cont hp a).continuousOn
  have hc := chord_pos hf hp ht ha (abs_le.mpr hb)
  refine ⟨(1+T/2)/chord Φ a b,by positivity,fun x hx => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left (hl (abs_le.mp hx)) (abs_nonneg x)).trans
    (chord_mul hx Φ a)

theorem shift_in_period (ht : LeastPeriod Φ T) (a t : ℝ) :
    ∃ b ∈ Ico (0:ℝ) T, ∀ x, Φ (t+x+b) = Φ (a+x) := by
  let f := fun b x => Φ (t+x+b)
  have hh : Function.Periodic f T := by
    intro b
    funext x
    unfold f
    rw [← add_assoc,ht.2.1]
  obtain ⟨b,hb,he⟩ := hh.exists_mem_Ico₀ ht.1 (a-t)
  refine ⟨b,hb,fun x => ?_⟩
  change f b x = Φ (a+x)
  rw [← he]
  unfold f
  congr 1
  ring

end Attract

end PeriodicFronts
