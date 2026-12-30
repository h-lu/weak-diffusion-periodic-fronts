module
public import Solutions.CutWidthPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrability and the formula for the exterior coefficient of the fourth line
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem rim_pos (hy : y ∈ Ico (f.z sLow) 1) : 0 < rim d f w y * B y :=
  mul_pos (rim_mem hn hf hw (outer_mem hf hy)).1 (B_pos (levels_open (outer_mem hf hy)))

theorem expense_pos (hy : y ∈ Ico (f.z sLow) 1) : 0 ≤ expense d f w y :=
  div_nonneg (sq_nonneg _) (rim_pos hn hf hw hy).le

theorem expense_cont : ContinuousOn (expense d f w) (Ico (f.z sLow) 1) :=
  ((envelope_cont hn hf hw).pow 2).div
    (((rim_cont hn hf hw).mono (fun _ hy => outer_mem hf hy)).mul B_cont.continuousOn)
    (fun _ hy => (rim_pos hn hf hw hy).ne')

theorem expense_eq (hy : y ∈ Ico (f.z sLow) 1) :
    expense d f w y =
      outerWidth d f w y * envelope d f w y ^ 2 / ((1+y)*(1-y)^2) := by
  have hu := (width_mem hn hf hw hy).1
  have hx := outer_mem hf hy
  have ha := sub_pos.mpr hy.2
  have hb := add_pos_of_pos_of_nonneg one_pos hx.1
  have he : rim d f w y = (1-y) / outerWidth d f w y := by
    rw [rim,factor_eq hn hf hw (press_pos hf hw hx) hx,
      span_outside hn hf hw (press_pos hf hw hx) (Ico_subset_Icc_self hy)]
    rfl
  rw [expense,he,Green.B_split]
  field_simp

theorem expense_bound (hy : y ∈ Ico (f.z sLow) 1) (hc : envelope d f w y ≤ C*(1-y)) :
    expense d f w y ≤ capLength d * C^2 / (1+f.z sLow) := by
  have hx := outer_mem hf hy
  have hu := width_mem hn hf hw hy
  have hi := pow_le_pow_left₀ (envelope_nonneg hn hf hw hy) hc 2
  have hz := add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1
  have ha := sub_pos.mpr hy.2
  have hb := add_pos_of_pos_of_nonneg one_pos hx.1
  have hh := (cap_spec hn).1.1
  rw [expense_eq hn hf hw hy]
  refine (div_le_div_of_nonneg_right (mul_le_mul hu.2.2 hi (sq_nonneg _) hh.le)
    (by positivity : 0 ≤ (1+y)*(1-y)^2)).trans ?_
  rw [mul_pow,← mul_assoc,mul_div_mul_right _ _ (pow_ne_zero 2 ha.ne')]
  exact div_le_div_of_nonneg_left (by positivity) hz (add_le_add_right hy.1 _)

theorem expense_int : IntegrableOn (expense d f w) (Ico (f.z sLow) 1) := by
  obtain ⟨C,_,hc⟩ := width_decay hn hf hw
  refine bounded_int (C := capLength d * C^2 / (1+f.z sLow)) (expense_cont hn hf hw) (fun y hy => ?_)
  rw [abs_of_nonneg (expense_pos hn hf hw hy)]
  exact expense_bound hn hf hw hy (hc y hy)

theorem norm_square : tailNorm d f w ^ 2 = ∫ y in Ico (f.z sLow) 1, expense d f w y :=
  sq_sqrt (setIntegral_nonneg measurableSet_Ico (fun _ hy => expense_pos hn hf hw hy))

end CutCost

end PeriodicFronts
