module
public import Solutions.LongUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The displacement bound at any long peak, in both directions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem peak_jump (hp : Recur.Peak d w G) (h : Region d (G 0) w) :
    |TrialFlow.project d (G 0) w - center d (G 0) w| ≤ 3*(TrialFlow.trial d (G 0) w).No := by
  have hi := CutCost.No_nonneg d (G 0) w
  rcases lt_trichotomy (TrialFlow.project d (G 0) w) (center d (G 0) w) with hs|hs|hs
  · linarith only [h.lower_jump hs,hi]
  · rw [hs,sub_self,abs_zero]
    positivity
  exact h.upper_jump hs (fun _ hx => (Ceiling.scaled_pressure hp.occurs hp.near.low
    hp.speed 0 hx).le) (length_at_peak hp h)

theorem third_bound (hp : Recur.Peak d w G) (h : Region d (G 0) w)
    (hu : 8/3 ≤ T) (hx : distance ((G 0).z sLow) = T^4) :
    let b := TrialFlow.trial d (G 0) w
    |b.third| ≤ 153/1000*b.Ni*b.No :=
  third_outer h.near h.valid h.speed h.regular hu hx (h.project_scale hx) (h.center_scale hx)
    (peak_jump hp h)

theorem Region.diagonal (h : Region d f w) (hx : x ∈ Icc 0 (f.z sLow)) :
    √(TraceCost.diag (f.z sLow) x) ≤ distance (f.z sLow) := by
  have hz := h.valid.level low_band
  have hp := (Ceiling.crossing_interior h.near h.valid low_band).1
  have hu := (diag_near_end hz hp hx).trans
    (sub_le_self _ (Reset.distance_nonneg (shorter hz hx)))
  apply sqrt_le_iff.mpr
  exact ⟨h.dist_pos.le,hu.trans (le_self_pow₀ (by linarith only [h.long]) (by decide))⟩

end LongRange

end PeriodicFronts
