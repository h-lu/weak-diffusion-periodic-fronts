module
public import Solutions.TraceRealized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Response in terms of the actual inner gradient and crossing span
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow

def span (f : Shape) := distance (f.z sLow) - distance (f.z sHigh)

def rate (f : Shape) := 64/100 * √(span f) + 8/100

theorem span_nonneg (hf : f.Valid d) : 0 ≤ span f :=
  sub_nonneg.mpr (Reset.distance_inc.monotoneOn (hf.level high_band) (hf.level low_band)
    (hf.z_anti low_band high_band high_band.1))

theorem rate_pos (f : Shape) : 0 < rate f := by unfold rate; positivity

theorem signal_abs (hf : f.Valid d) (hr : Regular f w) (hs : s ∈ band) :
    |TrialFlow.signal f w s| ≤ √(span f) * (TrialFlow.trial d f w).Ni := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (Ni_nonneg _ _ _))
  rw [sq_abs,mul_pow,sq_sqrt (span_nonneg hf),mul_comm]
  refine (signal_square hf hr hs).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact sub_le_sub_left (Reset.distance_inc.monotoneOn (hf.level high_band) (hf.level hs)
    (hf.z_anti hs high_band hs.2)) _

theorem gap_abs (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    |Sweep.localGap w (TrialFlow.signal f w)| ≤ 8/100 * (TrialFlow.trial d f w).Ni := by
  refine Sweep.gap_bound hw (signal_cont hf hw) (Ni_nonneg _ _ _) ?_
  intro t ht hl
  rw [← field_signal hf _ high_band,← field_signal hf _ (Cubic.level_mem ht),sub_sq_comm,
    mul_comm _ ((TrialFlow.trial d f w).Ni ^ 2)]
  exact (field_segment hf hr (hf.level high_band).1 (Reset.Z_bounds hf ht).2
    (Reset.Z_bounds hf ht).1).trans (mul_le_mul_of_nonneg_left
      (Reset.Z_last_distance hf hn ht hl) (sq_nonneg _))

theorem response_abs (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ rate f * (TrialFlow.trial d f w).Ni := by
  rw [rate,add_mul,mul_assoc]
  exact (Sweep.response_bound hf hw hp hy (fun _ hs => signal_abs hf hr hs)).trans
    (add_le_add (le_refl _) (gap_abs hn hf hw hr))

theorem interior_pos (hp : Recur.Peak d w G) :
    0 < (TrialFlow.trial d (G 0) w).Ni := by
  refine (Ni_nonneg _ _ _).lt_of_ne fun he => ?_
  obtain ⟨s,hs,h⟩ := hp.observed_change
  have hi := signal_abs (hp.occurs.1 0) (occurs_regular hp.occurs hp.near.low hp.speed 0) hs
  rw [← he,mul_zero,abs_nonpos_iff,TrialFlow.signal,sub_eq_zero,press,press] at hi
  exact h (mul_left_cancel₀ width_pos.ne' hi)

end TraceCost

end PeriodicFronts
