module
public import Solutions.TrialOptTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior, exterior and endpoint formulas for the optimized time derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def innerResponse (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  ∫ x in (0:ℝ)..y, response f w p x

theorem optRate_inner (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hy : y ∈ Icc 0 (f.z sLow)) :
    optRate d f w p y = innerResponse f w p y - priorRate f w y := by
  have hz := hf.level low_band
  have hy' := short_closed hz hy
  have hL := sub_pos.mpr hz.2
  have he : accumulated f w p (1-f.z sLow) y = innerResponse f w p y := by
    rw [accumulated,innerResponse,intervalIntegral.integral_of_le hy.1,
      intervalIntegral.integral_of_le hy.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [weighted,cut_left hL (by rw [sub_sub_cancel]; exact hx.2.trans hy.2),one_mul]
  have hd : dev f w (f.z sLow) = 0 := sub_self _
  rw [optRate,opt_inner hn hf hw hp hy.2,cutRate,he,actualRate,ite_eq_right hy'.2.ne,
    sub_sub_cancel,max_eq_right hy.2,afterRate,hd]
  field_simp
  ring

theorem optRate_outer (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hy : y ∈ Ico (f.z sLow) 1) :
    optRate d f w p y = (trial d f w).primitive p y +
      (trial d f w).factor y p * (B y * deriv (press f w) y + (1-y)*dev f w y) / 2 := by
  have he := Ico_subset_Icc_self hy
  have hm : 1 - (trial d f w).W y p ≤ y := sub_le_comm.mp (W_bounds hn hf hw hp he).2.1
  rw [optRate,opt_outer _ _ _ _ hy.1,cutRate,primitive_eq hf hw hp he,actualRate,
    ite_eq_right hy.2.ne,max_eq_left hm,sub_self,zero_add,afterRate_eq,
    factor_eq hn hf hw hp (outer_mem hf hy),span_outside hn hf hw hp he]
  ring

theorem optRate_one (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) :
    optRate d f w p 1 = (trial d f w).primitive p 1 := by
  have he := (hf.level low_band).2.le
  rw [optRate,opt_outer _ _ _ _ he,cutRate,actualRate,ite_eq_left rfl,add_zero,
    primitive_eq hf hw hp (right_mem_Icc.mpr he)]

end TrialFlow

end PeriodicFronts
