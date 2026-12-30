module
public import Solutions.CutOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior primitive bounds at any trial pressure, including the interface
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

def widthEnd (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) := (TrialFlow.trial d f w).W 1 p

def change (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  (TrialFlow.trial d f w).primitive p 1 - (TrialFlow.trial d f w).primitive p y

def totalChange (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  let l := widthEnd d f w p
  let u := (TrialFlow.trial d f w).W y p
  gain l u y + loss l u y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem apply_primitive (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    (TrialFlow.trial d f w).primitive p y =
      applyCut ((TrialFlow.trial d f w).W y p) (TrialFlow.response f w p) y :=
  primitive_eq hf hw hp hy

include hn

theorem end_mem (hp : 0 < p) : widthEnd d f w p ∈ Ioc (0:ℝ) 1 :=
  W_short hn hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)

theorem end_cap (hp : 0 < p) : widthEnd d f w p ≤ capLength d :=
  (W_bounds hn hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)).2.2

theorem change_nonneg (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    0 ≤ totalChange d f w p y :=
  add_nonneg (gain_nonneg (end_mem hn hf hw hp).1 hy.2 _) (loss_nonneg _ _ _)

theorem change_cost (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    let u := (TrialFlow.trial d f w).W y p
    totalChange d f w p y ≤ (|u-widthEnd d f w p|+(1-y)^2/u)/2 :=
  mass_difference (end_mem hn hf hw hp) (W_short hn hf hw hp hy)
    (ext_level hf hy) (W_bounds hn hf hw hp hy).2.1

theorem cost_edge (hp : 0 < p) :
    totalChange d f w p (f.z sLow) ≤ max (1-f.z sLow) (capLength d/2) := by
  simp only [totalChange,W_edge hn hf hw hp]
  exact interface_bound (end_mem hn hf hw hp) (hf.level low_band) (end_cap hn hf hw hp)

variable (hr : Regular f w)
include hr

theorem response_on_levels (hp : 0 < p) (hy : y ∈ levels) :
    |TrialFlow.response f w p y| ≤ ceiling f * (TrialFlow.trial d f w).Ni := by
  rw [← response_eq hf hw hy hp]
  exact response_ceiling hn hf hw hr hp hy

theorem full_cost (hp : 0 < p) :
    |(TrialFlow.trial d f w).primitive p 1| ≤
      (1-widthEnd d f w p/2) * (ceiling f * (TrialFlow.trial d f w).Ni) := by
  rw [apply_primitive hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)]
  exact full_abs (end_mem hn hf hw hp) (response_space hf hw hp)
    (fun _ hy => response_on_levels hn hf hw hr hp hy)

theorem change_bound (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    |change d f w p y| ≤ totalChange d f w p y * (ceiling f * (TrialFlow.trial d f w).Ni) := by
  rw [change,apply_primitive hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le),
    apply_primitive hf hw hp hy]
  exact cut_difference_abs (end_mem hn hf hw hp).1 (W_short hn hf hw hp hy).1 (ext_level hf hy)
    (response_space hf hw hp) (fun _ hx => response_on_levels hn hf hw hr hp hx)

end CutCost

end PeriodicFronts
