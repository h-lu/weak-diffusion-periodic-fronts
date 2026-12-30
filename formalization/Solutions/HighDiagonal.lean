module
public import Solutions.HighJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Diagonal estimates and the high observed level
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

theorem Zone.positive : 0 < f.z sLow := by linarith only [h.crossing]

theorem Zone.high_short : f.z sHigh ≤ 4/5 := by
  have hh := Observation.crossing_upper h.valid high_band
  change Sweep.reach f*f.z sHigh ≤ scaledMass d at hh
  linarith only [hh,h.mass.2,mul_le_mul_of_nonneg_right h.reach (h.valid.level high_band).1]

theorem Zone.diagonal (hx : x ∈ Icc 0 (f.z sLow)) :
    diag (f.z sLow) x ≤ distance (f.z sLow)/4+1/9 := by
  have hz := h.valid.level low_band
  rcases le_total x (4/5) with he|he
  · linarith only [short_diag hz h.positive hx he,h.far]
  have hi := tail_linear hz (shorter hz hx)
  have hp := add_pos_of_pos_of_nonneg one_pos hx.1
  have hv : 2/(1+x) ≤ 10/9 := (div_le_iff₀ hp).mpr (by linarith only [he])
  have hh := ObservationRate.diagonal hz h.positive hx (1/2)
  rw [ObservationRate.square] at hh
  linarith only [hi,hv,hh]

theorem Zone.diagonal_high :
    diag (f.z sLow) (f.z sHigh)+16/125 ≤ distance (f.z sLow)/4+1/9 := by
  have hh : f.z sHigh ≤ f.z sLow := by linarith only [h.high_short,h.crossing]
  linarith only [short_diag (h.valid.level low_band) h.positive
    ⟨(h.valid.level high_band).1,hh⟩ h.high_short,h.far]

theorem Zone.bound (hh : distance (f.z sLow)/4+1/9 ≤ H^2) : ObservationRate.Bound f H := by
  intro x hx
  exact (h.diagonal ⟨(h.valid.level high_band).1.trans hx.1,hx.2⟩).trans hh

end HighZone

end PeriodicFronts
