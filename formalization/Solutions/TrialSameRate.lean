module
public import Solutions.TrialSameResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Agreement of the optimized rates away from the single lower endpoint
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

namespace Transfer
variable (e : SameShape f g)
include e
variable (hf : f.Valid d) (w : ℝ → ℝ)
include hf

theorem prior_eq (hx : x ∈ Ioo (0:ℝ) 1) : priorRate f w x = priorRate g w x := by
  rw [priorRate,priorRate,dev_eq e hf w (Ioo_subset_Ico_self hx),grad_eq e w hx]

theorem after_eq (hx : x ∈ Ioo (0:ℝ) 1) : afterRate f w x = afterRate g w x := by
  rw [afterRate,afterRate,dev_eq e hf w (Ioo_subset_Ico_self hx),prior_eq e hf w hx]

theorem actualRate_eq (hl : 0 < l) (hy : y ∈ Ioc (0:ℝ) 1) :
    actualRate f w l y = actualRate g w l y := by
  rcases hy.2.eq_or_lt with rfl|he
  · simp [actualRate]
  have hm : max y (1-l) ∈ Ioo (0:ℝ) 1 :=
    ⟨hy.1.trans_le (le_max_left _ _),max_lt he (sub_lt_self _ hl)⟩
  rw [actualRate,actualRate,prior_eq e hf w hm,prior_eq e hf w ⟨hy.1,he⟩,after_eq e hf w hm]

variable (hn : Near d) (hw : Speed w)
include hn hw

theorem rate_eq (hp : 0 < p) (hy : y ∈ Ioc (0:ℝ) 1) :
    optRate d f w p y = optRate d g w p y := by
  rw [optRate,optRate,cutRate,cutRate,accumulated_eq e hf w,
    actualRate_eq e hf w (opt_mem hn hf hw hp hy.2).1 hy,optWidth_eq e hf w p hy.2]

theorem speed_eq (hy : y ∈ Ioo (0:ℝ) 1) :
    restSpeed d f w (press f w) y = restSpeed d g w (press g w) y := by
  have hx := Ioo_subset_Ico_self hy
  have hp := press_pos hf hw hx
  rw [restSpeed,restSpeed,restRate,restRate,rate_eq e hf w hn hw hp (right_mem_Ioc.mpr zero_lt_one),
    rate_eq e hf w hn hw hp (Ioo_subset_Ioc_self hy),h_eq e w hx,grad_eq e w hy]

end Transfer

end TrialFlow

end PeriodicFronts
