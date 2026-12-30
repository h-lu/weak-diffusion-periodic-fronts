module
public import Solutions.GridLowerSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transfer at the projected pressure below the center
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}

def capacity (d : ℝ) (f : Shape) (p : ℝ) :=
  UpperPrice.reserve d f*p + (1-f.z sLow)/2

theorem transfer_eq (hn : Near d) (hf : f.Valid d) :
    LowerPrice.transfer d f ^ 2*(1+f.z sLow) = LowerPrice.length f*capLength d := by
  have hi := ratio_pos hn (hf.level low_band)
  have hb := add_pos_of_pos_of_nonneg zero_lt_one (hf.level low_band).1
  have hc := (cap_spec hn).1.1
  rw [LowerPrice.transfer,sq_sqrt (div_nonneg (LowerPrice.length_pos hf).le hi.le),ratio]
  field_simp

theorem tariff_eq (hn : Near d) (hf : f.Valid d) (hp : 0 < p) :
    LowerPrice.tariff d f p ^ 2*(1+f.z sLow) = LowerPrice.length f*capacity d f p := by
  have hb := add_pos_of_pos_of_nonneg zero_lt_one (hf.level low_band).1
  rw [LowerPrice.tariff,sq_sqrt (mul_pos (LowerPrice.length_pos hf)
    (LowerPrice.gain_pos hn hf hp)).le,UpperPrice.gain,capacity,mul_assoc,div_mul_cancel₀ _ hb.ne']

def LowerBound (d : ℝ) (f : Shape) (w : ℝ → ℝ) (u : ℝ) :=
  let p := TrialFlow.project d f w
  p^2*((1+f.z sLow)^3*coefficient d f w^2)*|p-center d f w|^2 ≤
    4*LowerPrice.length f*u*(TrialFlow.trial d f w).No^2

theorem lower_transfer (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (ho : TrialFlow.project d f w < center d f w) :
    LowerBound d f w (capLength d) ∧
    LowerBound d f w (capacity d f (TrialFlow.project d f w)) := by
  have hl := CutCost.project_below hf hw ho (right_mem_Icc.mpr (hf.level low_band).1)
  have ha := LowerPrice.estimate hn hf hw hr ho le_rfl hl
  have hb := LowerPrice.shift_estimate hn hf hw hr ho le_rfl hl
  simp only [LowerPrice.required,sub_self,mul_zero,add_zero] at ha hb
  have hp := project_pos (d := d) hf hw
  have hz := add_pos_of_pos_of_nonneg zero_lt_one (hf.level low_band).1
  have he := lower_room hn hf hw ho
  exact ⟨transfer_square hp hz (LowerPrice.length_pos hf) (coefficient_pos hn hf hw)
    (abs_nonneg _) (sqrt_nonneg _) (CutCost.No_nonneg _ _ _) (displacement hn hf hw)
    he.1 (transfer_eq hn hf) ha,
    transfer_square hp hz (LowerPrice.length_pos hf) (coefficient_pos hn hf hw)
    (abs_nonneg _) (sqrt_nonneg _) (CutCost.No_nonneg _ _ _) (displacement hn hf hw)
    he.2 (tariff_eq hn hf hp) hb⟩

end Grid

end PeriodicFronts
