module
public import Solutions.CappedRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tracked physical segments give the ordinary estimate and the finite moment phase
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

structure Tracked (ν γ T C : ℝ) (Y Φ : ℝ → X d) (θ : ℕ → ℝ) (q : X d) : Prop where
  start : Φ (θ 0) = q
  step : ∀ j, |θ (j+1)-θ j-T| ≤ C*envelope ν γ (j*T) (Y 0) q
  close : ∀ j : ℕ, ∀ a ∈ Icc (0:ℝ) T,
    dist (Y (j*T+a)) (Φ (θ j+a)) ≤ C*envelope ν γ (j*T) (Y 0) q

def lag (θ : ℕ → ℝ) (T : ℝ) (j : ℕ) := θ j - (j:ℝ)*T

theorem lag_dist (θ : ℕ → ℝ) (T : ℝ) (j : ℕ) :
    dist (lag θ T j) (lag θ T (j+1)) = |θ (j+1)-θ j-T| := by
  rw [dist_comm,Real.dist_eq]
  congr 1
  unfold lag
  rw [Nat.cast_add,Nat.cast_one]
  ring

namespace Tracked
variable (h : Tracked ν γ T C Y Φ θ q)
include h

theorem sampled (hT : 0 < T) (j : ℕ) :
    dist (Y (j*T)) (Φ (θ j)) ≤ C*envelope ν γ (j*T) (Y 0) q := by
  simpa only [add_zero] using h.close j 0 (left_mem_Icc.mpr hT.le)

theorem along (hT : 0 < T) (hc : 0 < C) (hg : 0 < γ) (ht : 0 ≤ t) :
    dist (Y t) (Φ (t+phaseShift θ T t)) ≤
      C*exp (γ*T) * envelope ν γ t (Y 0) q := by
  let j := phaseIndex T t
  let a := t - j*T
  have ha : a ∈ Icc (0:ℝ) T := phaseIndex_mem hT ht
  have he : (j:ℝ)*T+a = t := add_sub_cancel _ _
  have hp : t + phaseShift θ T t = θ j + a := by
    change t+(θ j-j*T) = θ j+(t-j*T)
    ring
  have hh := (h.close j a ha).trans
    (mul_le_mul_of_nonneg_left (envelope_segment hg ha.1 ha.2 ν (j*T) (Y 0) q) hc.le)
  rwa [he,← hp,← mul_assoc] at hh

theorem ordinary (hp : RegularPeriodic ε η Φ)
    (hT : 0 < T) (hc : 0 < C) (hν : 0 < ν) (hg : 0 < γ) :
    (∀ t : ℝ, 0 ≤ t → distZero (Y t) Φ ≤ C*exp (γ*T)*envelope ν γ t (Y 0) q) ∧
    (weighted (moment d 1) (Y 0) q < ⊤ → ∃ u : ℝ, PhaseLimit Y Φ u) := by
  refine ⟨fun t ht => (distZero_le _ _ _).trans (h.along hT hc hg ht),fun hw => ?_⟩
  obtain ⟨u,hu⟩ := phaseShift_limit hT hν hg hw h.step
  have he := ((envelope_tendsto hν hg (Y 0) q).const_mul (C*exp (γ*T))).add
    (phaseShift_converge hp hu)
  rw [mul_zero,add_zero] at he
  refine ⟨u,squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (dist_triangle _ _ _).trans (add_le_add (h.along hT hc hg ht) le_rfl)

end Tracked

end Attract

end PeriodicFronts
