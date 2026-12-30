module
public import Solutions.ObservedCutGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior change of the primitive with a localized observation bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedCut
open TrialFlow TraceCost ObservationRate Sweep CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {J : ℝ}

theorem fourth (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hj : Global d f w J) :
    let b := TrialFlow.trial d f w
    |b.fourth| ≤ J*tailNorm d f w*b.Ni*b.No := by
  let T := J*(TrialFlow.trial d f w).Ni
  have ht := hj.nonneg
  have hc : 0 ≤ T := mul_nonneg ht (Ni_nonneg _ _ _)
  have he (y : ℝ) (hy : y ∈ Ico (f.z sLow) 1) :
      (diffPrim d f w y)^2 ≤ expense d f w y * (rim d f w y * B y) * T^2 := by
    have hx := Ico_subset_Icc_self hy
    have hp := press_pos hf hw (outer_mem hf hy)
    have h : |diffPrim d f w y| ≤ CutCost.envelope d f w y * T :=
      (change_abs hn hf hw hj hp hx).trans
        (mul_le_mul_of_nonneg_right (change_cost hn hf hw hp hx) hc)
    rw [expense,div_mul_cancel₀ _ (rim_pos hn hf hw hy).ne',← mul_pow,← sq_abs (diffPrim _ _ _ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hh := completing (sq_nonneg _) (fourth_pair hn hf hw (expense_int hn hf hw) hr he)
  rw [← norm_square hn hf hw] at hh
  have hu := tailNorm_nonneg d f w
  have hv := No_nonneg d f w
  have hi := Ni_nonneg d f w
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  unfold T at hh
  exact hh.trans_eq (by ring)

theorem necessary (hp : Recur.Peak d w G) (hj : Global d (G 0) w J)
    (h : let b := TrialFlow.trial d (G 0) w
         2*(b.first+b.second+b.third) ≤ a*b.Ni^2 + 2*k*b.Ni*b.No)
    (ht : tailNorm d (G 0) w ≤ t) :
    (1-a)*EdgeGain.budget d ≤ (k+J*t)^2 := by
  let b := TrialFlow.trial d (G 0) w
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  have hh := (le_abs_self b.fourth).trans (fourth hp.near (hp.occurs.1 0) hp.speed hr hj)
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hj.nonneg) (Ni_nonneg d (G 0) w)) (No_nonneg d (G 0) w)
  apply CutCost.necessary (interior_pos hp) (EdgeGain.budget_pos hp.near) (y := b.No)
  have he := EdgeGain.threshold hp
  dsimp only [b] at h hh he ⊢
  linarith only [hh.trans hi,h,he]

end ObservedCut

end PeriodicFronts
