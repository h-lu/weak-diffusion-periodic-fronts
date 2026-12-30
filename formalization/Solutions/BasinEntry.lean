module
public import Solutions.Envelope
public import Solutions.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The open basin and the true forward limit from a single positive-time entry
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η : ℝ}

variable {U : Evolution d} {Φ : ℝ → X d} {C ν decayRate ρ : ℝ} {q₀ : D d}

theorem LocalBounds.entry (h : LocalBounds U Φ C ν decayRate ρ)
    (hU : Flow ε η U) (hν : 0 < ν) (hr : 0 < decayRate)
    {s θ : ℝ} (hs : 0 < s) (he : dist (U q₀ s) (Φ θ) ≤ ρ) :
    q₀ ∈ basin U Φ := by
  have ht : Tendsto (fun t : ℝ => t + -s) atTop atTop :=
    tendsto_atTop_add_const_right _ (-s) tendsto_id
  have hh := ((envelope_tendsto hν hr (U q₀ s) (Φ θ)).comp ht).const_mul C
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => distZero_nonneg _ _) ?_ hh
  filter_upwards [eventually_ge_atTop s] with t ht'
  have ht₁ : 0 ≤ t + -s := by linarith only [ht']
  have h₁ := (h θ _ he).1 (t + -s) ht₁
  rw [hU.2.2.2.1 q₀ s (t + -s) hs ht₁,show s + (t + -s) = t by ring] at h₁
  exact h₁

theorem LocalBounds.meets_orbit (h : LocalBounds U Φ C ν decayRate ρ)
    (hU : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (hν : 0 < ν) (hr : 0 < decayRate) (hρ : 0 < ρ)
    (hi : (Plan.omega U q₀ ∩ range Φ).Nonempty) : q₀ ∈ basin U Φ := by
  obtain ⟨t,ht,he⟩ := omega_orbit_sequence hi
  obtain ⟨j,hj,hu⟩ := ((ht.eventually (eventually_gt_atTop 0)).and
    (he.eventually_lt_const hρ)).exists
  obtain ⟨θ,hθ⟩ := hp.min_dist (U q₀ (t j))
  exact h.entry hU hν hr hj (hθ.le.trans hu.le)

theorem LocalBounds.open_basin (h : LocalBounds U Φ C ν decayRate ρ)
    (hU : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (hν : 0 < ν) (hr : 0 < decayRate) (hρ : 0 < ρ) : IsOpen (basin U Φ) := by
  refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
  change Tendsto (fun t => distZero (U q t) Φ) atTop (𝓝 0) at hq
  obtain ⟨t,ht,hu⟩ := ((eventually_gt_atTop (0:ℝ)).and (hq.eventually_lt_const hρ)).exists
  obtain ⟨θ,hθ⟩ := hp.min_dist (U q t)
  have hc : Continuous (fun p => dist (U p t) (Φ θ)) :=
    (hU.2.2.1 t ht).dist continuous_const
  filter_upwards [(hc.tendsto q).eventually_lt_const (hθ.trans_lt hu)] with p h₁
  exact h.entry hU hν hr ht h₁.le

end PeriodicFronts
