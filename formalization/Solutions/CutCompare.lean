module
public import Solutions.CutInterface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integration of upper and lower bounds against a clipped weight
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

variable {F U : ℝ → ℝ}

def applyCut (l : ℝ) (F : ℝ → ℝ) (y : ℝ) :=
  ∫ x in (0:ℝ)..y, cutWeight l x * F x

theorem continuous_cut (l : ℝ) (hF : ContinuousOn F (Icc (0:ℝ) 1)) :
    ContinuousOn (fun x => cutWeight l x * F x) (Icc (0:ℝ) 1) :=
  (cutWeight_cont l).continuousOn.mul hF

theorem on_interval (hF : ContinuousOn F (Icc (0:ℝ) 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : a ≤ b) : IntervalIntegrable F volume a b :=
  (hF.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc h

theorem apply_scale (l y a : ℝ) (F : ℝ → ℝ) :
    applyCut l (fun x => a*F x) y = a*applyCut l F y := by
  unfold applyCut
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem apply_neg (l y : ℝ) (F : ℝ → ℝ) :
    applyCut l (fun x => -F x) y = -applyCut l F y := by
  simpa only [neg_one_mul] using apply_scale l y (-1) F

theorem weighted_upper (hU : ContinuousOn U (Icc (0:ℝ) 1))
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hu : ∀ x ∈ levels, 0 ≤ U x) (h : ∀ x ∈ levels, F x ≤ C) :
    (∫ x in a..b, U x * F x) ≤ (∫ x in a..b, U x) * C := by
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab
    (on_interval (hU.mul hF) ha hb hab) ((on_interval hU ha hb hab).mul_const C) ?_
  intro x hx
  have hi : x ∈ levels := ⟨ha.trans hx.1.le,hx.2.trans_le hb⟩
  exact mul_le_mul_of_nonneg_left (h _ hi) (hu _ hi)

theorem full_upper (hl : l ∈ Ioc (0:ℝ) 1) (hF : ContinuousOn F (Icc (0:ℝ) 1))
    (h : ∀ x ∈ levels, F x ≤ C) :
    applyCut l F 1 ≤ (1-l/2) * C := by
  rw [← total hl]
  exact weighted_upper (cutWeight_cont l).continuousOn hF le_rfl le_rfl zero_le_one
    (fun _ hx => (cutWeight_mem hl.1 hx.2.le).1) h

theorem full_abs (hl : l ∈ Ioc (0:ℝ) 1) (hF : ContinuousOn F (Icc (0:ℝ) 1))
    (h : ∀ x ∈ levels, |F x| ≤ C) :
    |applyCut l F 1| ≤ (1-l/2) * C := by
  refine abs_le.mpr ⟨?_,full_upper hl hF (fun _ hx => (abs_le.mp (h _ hx)).2)⟩
  have hi := full_upper hl (F := fun x => -F x) hF.neg
    (C := C) (fun _ hx => neg_le.mpr (abs_le.mp (h _ hx)).1)
  rw [apply_neg] at hi
  exact neg_le.mp hi

theorem tail_upper (hl : 0 < l) (hy : y ∈ Icc (0:ℝ) 1)
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (h : ∀ x ∈ levels, F x ≤ C) :
    applyCut l F 1 - applyCut l F y ≤ tail l (1-y) * C := by
  have hc := continuous_cut l hF
  have hi := on_interval hc le_rfl hy.2 hy.1
  have hj := on_interval hc hy.1 le_rfl hy.2
  unfold applyCut
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,add_sub_cancel_left,
    ← cut_tail hl hy.2]
  exact weighted_upper (cutWeight_cont l).continuousOn hF hy.1 le_rfl hy.2
    (fun _ hx => (cutWeight_mem hl hx.2.le).1) h

end CutCost

end PeriodicFronts
