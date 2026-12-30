module
public import Solutions.HighFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exterior pressure jump estimate above the balanced value
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Zone d f w)
include h

theorem Zone.pivot_lower : 991/1000 ≤ pivot d f w := by
  linarith only [pivot_cap h.near h.valid h.speed,h.rho]

theorem Zone.pivot_mass_rate : 889/1000 ≤ (1+pivot d f w)*scaledMass d := by
  have hh : 1991/1000 ≤ 1+pivot d f w := by linarith only [h.pivot_lower]
  exact (by norm_num : (889:ℝ)/1000 ≤ 1991/1000*(447/1000)).trans
    (mul_le_mul hh h.mass.1 (by norm_num) (by linarith only [h.pivot_lower]))

theorem Zone.pivot_factor : 1-pivot d f w ≤ 2*(1+pivot d f w)*(1003/1000-1) := by
  linarith only [h.pivot_lower]

theorem Zone.rate :
    4*(1003/1000)*(77/50)*Ceiling.scaled d^2 ≤
      2*(1+f.z sLow)^3*(985/1000*(889/1000))^2*(9/5)^2 := by
  have hz : 1999/1000 ≤ 1+f.z sLow := by linarith only [h.crossing]
  linarith only [pow_le_pow_left₀ (Ceiling.scaled_pos h.near.low).le h.ceiling.2 2,
    pow_le_pow_left₀ (by norm_num) hz 3]

omit h in
theorem above (hs : Recur.Peak d w G) (hh : Zone d (G 0) w)
    (hp : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hq : 4 ≤ TrialFlow.project d (G 0) w) :
    |TrialFlow.project d (G 0) w - center d (G 0) w| ≤
      9/5*(TrialFlow.trial d (G 0) w).No := by
  have ht := test (hh.floor_ratio hq) (GeometricLoss.normalized_mem hs hp)
  exact GeometricLoss.upper_jump hs hp (by norm_num) hh.pivot_mass_rate
    (by norm_num) (hh.upper_shell hp) (by norm_num) hh.pivot_factor
    (hh.width_fit hq (hh.upper hp) (hh.upper_radius hp))
    (by norm_num) ht le_rfl (by norm_num) hh.rate

end HighZone

end PeriodicFronts
