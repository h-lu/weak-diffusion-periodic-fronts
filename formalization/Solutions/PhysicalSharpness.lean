module
public import Solutions.PulseSlow
public import Solutions.BareInstability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# All sharpness assertions from the two local upper estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {U : Evolution d} {C ν decayRate ρ w : ℝ}

/-- All radii are chosen before the moment exponent, perturbation and test time.
This step needs no small-moment restriction for the upper bound. -/
theorem sharpness_of_bounds (hε : 0 < ε) (hη : 0 < η) (hU : Dynamics ε η U)
    (hY : RegularPeriodic ε η Y) (hc : 0 < C) (hv : 0 < ν) (hl : 0 < decayRate)
    (hr : 0 < ρ) (hw : 0 < w) (h : LocalBounds U Y C ν decayRate ρ)
    (he : WeightedPhase U Y C ν decayRate w) : StabilityClaims U Y := by
  obtain ⟨n,M,r,ht,hρ⟩ := Pulse.tube_of_local hε hη hU hY hc hv hl hr h
  refine ⟨⟨C,ν,decayRate,r,min w r,hc,hv,hl,ht.size,lt_min hw ht.size,min_le_right _ _,
    fun θ x hx => h θ x (hx.trans hρ),?_,?_⟩,ht.slow,unstable_bare hε hη hU.1.1 hY⟩
  · intro θ x hx
    exact he θ x (hx.trans (ENNReal.ofReal_le_ofReal (min_le_left w r)))
  · intro u hu
    obtain ⟨B,hB,hb⟩ := moment_upper (d := d) hv hl hu
    obtain ⟨b,hb',ha⟩ := ht.sharp hu
    exact ⟨B,b,hB,hb',hb Y,ha⟩

end PeriodicFronts
