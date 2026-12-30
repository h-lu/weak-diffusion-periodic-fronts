module
public import Solutions.RecurActive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exact compact maximum criterion for the remaining nonlinear assertion
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open SpaceJet
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow

theorem rigid_iff_no_peak (hn : Near d) (hw : Speed w) (hf : Anchor d w f) :
    RigidLimit d w f ↔ ∀ G, ¬Peak d w G := by
  rw [Moving.rigid_iff_flat hn.low hw hf]
  constructor
  · intro h G hp
    obtain ⟨s,hs,he⟩ := hp.observed_change
    exact he (h G hp.occurs 0 s hs)
  intro h G ho t s hs
  have hz : (TrialFlow.trial d (G t) w).H = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (H_nonneg hn (ho.1 t) hw)
    obtain ⟨U,hU⟩ := peak_of_positive hn hw ho t hp
    exact h U hU
  obtain ⟨_,hp⟩ := (H_constant hn (ho.1 t) hw).mp hz
  exact mul_left_cancel₀ width_pos.ne'
    ((hp _ ((ho.1 t).level hs)).trans (hp _ ((ho.1 t).level low_band)).symm)

theorem near_iff_no_peak :
    NearRigidityGoal ↔ ∀ d w G, ¬Peak d w G := by
  constructor
  · intro h d w G hp
    obtain ⟨f,hf⟩ := anchor_goal d hp.near.low w hp.speed
    exact (rigid_iff_no_peak hp.near hp.speed hf).mp (h d hp.near w hp.speed f hf) G hp
  exact fun h _ hn _ hw _ hf => (rigid_iff_no_peak hn hw hf).mpr (h _ _)

theorem reduce_to_peaks (h : ∀ d w G, ¬Peak d w G) : Classification ∧ Stability :=
  Attract.PastFlow.Gauge.reduce_to_near (near_iff_no_peak.mpr h)

theorem by_rate (h : ∀ d w G, Peak d w G → let b := TrialFlow.trial d (G 0) w
    payoffRate d (G 0) w b.c b.h ≠ 0) : Classification ∧ Stability :=
  reduce_to_peaks fun _ _ _ hp => h _ _ _ hp hp.zero_rate

theorem by_response (h : ∀ d w G, Peak d w G → let b := TrialFlow.trial d (G 0) w
    2*(b.first + b.second + b.third + b.fourth) < b.Ni^2 + (1-b.Eo)*b.No^2) :
    Classification ∧ Stability :=
  reduce_to_peaks fun _ _ _ hp => (h _ _ _ hp).not_ge hp.threshold

end Recur

end PeriodicFronts
