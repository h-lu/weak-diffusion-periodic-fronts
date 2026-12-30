module
public import Solutions.ShiftMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform and short-span bounds before dividing by the speed weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Stationary TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

def diff (f : Shape) (w U : ℝ → ℝ) (v : ℝ) :=
  late w (mismatch f w U v) - Sweep.early w (mismatch f w U v)

def ordinary (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  17877/100000 * envelope f w v + 321187/3000000 * share f w v

def brief (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  105/1000 * envelope f w v + 239/1000 * share f w v

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
  (h : Law (f.z sLow) U T)
include hf hw hv

theorem envelope_pos : 0 ≤ envelope f w v :=
  (share_bounds hf hw hv).1.trans (le_max_right _ _)

include h

theorem short_diff :
    |diff f w U v| ≤ brief f w v * √(TraceCost.span f) * T := by
  have hm := envelope_pos hf hw hv
  have hs := (share_bounds hf hw hv).1
  have ht := h.norm
  refine le_trans (speed_moments (a := envelope f w v*(√(TraceCost.span f)*T)) (b := 0)
    (l := share f w v*(√(TraceCost.span f)*T)) (r := 0) hw (mismatch_cont hf hv h w)
      (by positivity) le_rfl (by positivity) le_rfl ?_ ?_) ?_
  · intro t hu
    rw [zero_mul,add_zero]
    have hi := Cubic.level_mem (Ioo_subset_Icc_self hu)
    exact (mismatch_early hf hv w hi).trans (mul_le_mul_of_nonneg_left
      (interp_short hf h hi) hm)
  · intro t hu hl
    rw [zero_mul,add_zero]
    exact (mismatch_late hf hw hv (Ioo_subset_Icc_self hu) hl).trans
      (mul_le_mul_of_nonneg_left (interp_short hf h
        (Cubic.level_mem (Ioo_subset_Icc_self hu))) hs)
  rw [brief]
  exact le_of_eq (by ring)

include hn

theorem ordinary_diff : |diff f w U v| ≤ ordinary f w v * T := by
  have hm := envelope_pos hf hw hv
  have hs := (share_bounds hf hw hv).1
  have ht := h.norm
  refine le_trans (speed_moments (a := envelope f w v*T*(1178/1000))
    (b := envelope f w v*T*(216/1000)) (l := share f w v*T*(1/6))
    (r := share f w v*T*(2923/1000)) hw (mismatch_cont hf hv h w)
      (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_) ?_
  · intro t hu
    have hi := Cubic.level_mem (Ioo_subset_Icc_self hu)
    refine (mismatch_early hf hv w hi).trans ((mul_le_mul_of_nonneg_left
      (interp_early hn hf h hu) hm).trans ?_)
    exact le_of_eq (by ring)
  · intro t hu hl
    have hj := Ioo_subset_Icc_self hu
    refine (mismatch_late hf hw hv hj hl).trans ((mul_le_mul_of_nonneg_left
      (interp_late hn hf h hj hl) hs).trans ?_)
    exact le_of_eq (by ring)
  rw [ordinary]
  exact le_of_eq (by ring)

end ShiftMode

end PeriodicFronts
