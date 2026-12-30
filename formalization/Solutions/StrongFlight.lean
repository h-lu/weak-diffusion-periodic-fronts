module
public import Solutions.StrongPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction of the weight transport to a finite-time estimate in X
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

variable {n : ST}

theorem near_profile (c : ProfileControl ε ν M K Φ n)
    (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t) (p : X d) (s x : ℝ) :
    |evolveN hε hη (base p) t x - n s x| ≤
      2 * dist (evolveX hε hη (base p) t) (Φ s) := by
  have hp := positive_evolve hε hη p
  have hn := c.rep.2.2.2.2 s (mem_univ _)
  exact ((Strong.JetBounds.of_states (hp.reg.contDiff ht) hn.2.1
    (hp.ae t ht) hn.1).point x).1

theorem flight_of_segment (c : ProfileControl ε ν M K Φ n)
    (hc : RegularPeriodic ε η Φ) (ht : 0 < T) (hp : Function.Periodic Φ T)
    (hε : 0 < ε) (hη : 0 < η) (hν : 0 < ν) (hv : ν = edgeRate ε Φ T)
    (hl : 0 < L) (hρ : 0 < ρ) (h : SegmentLipschitz (evolveX hε hη) Φ T L ρ) :
    ∃ V δ, Flight ν T (advance ε ν T) V δ (evolveX hε hη) Φ := by
  have hm := c.cap
  let δ := min ρ (ε*ν/2/((7+2*M)*L))
  have hr : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC⟩ := Strong.phase_cost c hc hν
  suffices hh : ∃ V, Flight ν T (advance ε ν T) V δ (evolveX hε hη) Φ by
    exact hh.imp fun _ hv => ⟨δ,hv⟩
  refine flight_of_comparison (K := K) (M := M) (physical_flow d hε hη)
    hc.1 hp ht hε hν hv hl hr hC ?_
  intro p s hps
  have hd := h p s (hps.trans (min_le_left _ _))
  refine ⟨_,_,c.compare hε hη hc hν (mul_nonneg hl.le dist_nonneg) hd ?_⟩
  intro t ht₀ x
  have hi := (near_profile c hε hη ht₀.1 p (s+t) x).trans
    (mul_le_mul_of_nonneg_left (hd _ (Ioc_subset_Icc_self ht₀)) (by norm_num))
  have hu := (le_div_iff₀ (show 0 < (7+2*M)*L by positivity)).mp
    (hps.trans (min_le_right _ _))
  linarith only [hu,mul_le_mul_of_nonneg_left hi hm.le]

end Attract

end PeriodicFronts
