module
public import Solutions.FixedActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior inequalities for a common comparison pressure at all levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace FixedTail
open TrialFlow EndGap CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Radial Moving

variable (hn : Near d) (hw : Speed w) (ho : Occurs d G)
include hn hw ho

theorem comparison (t : ℝ) (hq : 0 < q) (hc : mass (G t) w q (capLength d) ≤ gap d)
    (hy : y ∈ Ico ((G t).z sLow) 1) :
    let f := G t
    let U := outerWidth d f w y
    let L := widthEnd d f w (press f w y)
    let F := fun a => q * mass f w q a
    F U - F L ≤ (1-y)/2 ∧
      (U < L → F L - F U ≤
        min (q*gap d - F (1-y)) ((q*Ceiling.scaled d-1)*volumeFactor y -
          q*(Sweep.reach f - JointMass.tariff f)*(1-y)^2)) := by
  have hf := ho.1 t
  have hv := outer_mem hf hy
  have hp := press_pos hf hw hv
  have hu := W_short hn hf hw hp (Ico_subset_Icc_self hy)
  have hl := end_mem hn hf hw hp
  dsimp only [outerWidth]
  constructor
  · rw [← mul_sub]
    rcases le_or_gt ((TrialFlow.trial d (G t) w).W y (press (G t) w y))
        (widthEnd d (G t) w (press (G t) w y)) with h|h
    · have hi := (mass_inc hf hw hq).monotoneOn (short_strip (Ioc_subset_Icc_self hu))
        (short_strip (Ioc_subset_Icc_self hl)) h
      exact (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hi)).trans
        (half_pos (sub_pos.mpr hy.2)).le
    exact (surplus hn hf hw hp hq hc (Ico_subset_Icc_self hy) h).trans
      (UpperPrice.actual_excess hf hw hv)
  intro h
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left (deficit hn hf hw hp hq hc hy h) hq.le).trans ?_
  refine le_min ?_ (excess_le hn hw ho t hv hq)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (actual_order hf hy) _) hq.le

end FixedTail

end PeriodicFronts
