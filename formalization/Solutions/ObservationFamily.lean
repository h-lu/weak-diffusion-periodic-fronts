module
public import Solutions.ObservationInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common pair of observation bounds for all trial intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Family (d : ℝ) (f : Shape) (w : ℝ → ℝ) (H X C : ℝ) : Prop where
  positive : 0 ≤ H
  extent : 0 ≤ X
  gap : 0 ≤ C
  pair : Pair d f w H X
  error : |localGap w (TrialFlow.signal f w)| ≤ C*(TrialFlow.trial d f w).Ni

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem from_pair (h : Pair d f w H X) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hC : gapRate f ≤ C) : Family d f w H X C := by
  have hi := Ni_nonneg d f w
  refine ⟨hH,hX,(gapRate_nonneg f).trans hC,h,le_trans ?_ (mul_le_mul_of_nonneg_right hC hi)⟩
  rw [gapRate,min_mul_of_nonneg _ _ hi]
  exact le_min (gap_abs hn hf hw hr) (gap_span hf hw hr)

theorem located (hH : 0 < H) (hb : Bound f H) (hC : gapRate f ≤ C) :
    Family d f w H 0 C :=
  from_pair hn hf hw hr (pair_of_bound hn hf hw hr hH hb) hH.le le_rfl hC

theorem extended : Family d f w (1178/1000) (216/1000) (8/100) :=
  from_pair hn hf hw hr (signed_limits hn hf hw hr) (by norm_num) (by norm_num) (min_le_left _ _)

theorem constant_span : Family d f w (√(span f)) 0 (gapRate f) :=
  from_pair hn hf hw hr (span_limits hn hf hw hr) (sqrt_nonneg _) le_rfl le_rfl

omit hn hf hw hr in
theorem fit_all (hH : 0 ≤ H) (hC : 0 ≤ C) : Fits H 0 C (21/40) (554/1000*H+C) := by
  apply fit_simple (by norm_num) hC
  · linarith only [hH]
  have h := span_budget H (x := 21/40) (by constructor <;> norm_num)
  unfold quadratic
  exact h.trans_eq (by ring)

omit hn hr in
theorem Family.full (h : Family d f w H 0 C) (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ (554/1000*H+C) * (TrialFlow.trial d f w).Ni := by
  have hi := mul_pos (mul_pos hp (B_pos (levels_open hy))) (reach_pos hf)
  exact point hf hw h.pair h.positive h.extent h.gap h.error hy hp le_rfl hi.le
    (by norm_num [ShareBound.average,denom]) (fit_all h.positive h.gap)

end ObservationRate

end PeriodicFronts
