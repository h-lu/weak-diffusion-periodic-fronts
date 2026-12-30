module
public import Solutions.PastNonzero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary nontrivial ancient variation for failure of the physical estimate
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

structure History (ε η ν T s : ℝ) (Φ : ℝ → X d) (n : ST) (A : Vector) : Prop where
  rate : 0 < ν
  profile : FullProfile ε Φ n
  linear : A.Linear ε η (electric (translates Φ s)) (Family.refN n s)
  aligned : Aligned d ε ν T s (electric Φ) n A
  transverse : ∀ b, ¬ Tangential ε s (electric Φ) n A b

theorem profile_full (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : ClassicalDensity ε univ Φ n) : FullProfile ε Φ n := by
  obtain ⟨m,hm⟩ := Pulse.profile_of_periodic hε hη hc
  have he : n = m := by
    funext t
    have ha := slice_periodic hε hη hc.1 hn t
    have hb := slice_periodic hε hη hc.1 hm.classical t
    exact Measure.eq_of_ae_eq (ha.ae.trans hb.ae.symm) ha.smooth.continuous hb.smooth.continuous
  rwa [he]

theorem history_of_obstruction (hε : 0 < ε) (hη : 0 < η)
    (hp : FirstReturn W ε η Φ T) (hv : Equipped ε η Φ T)
    (ho : Obstruction (edgeRate ε Φ T) T (evolveX hε hη) Φ) :
    ∃ s n A, History ε η (edgeRate ε Φ T) T s Φ n A := by
  obtain ⟨hν,H,K,n,c⟩ := hv
  have hc := hp.1.1
  have ht := hp.2.2.1.1
  have hr := hp.2.2.1.2.1
  obtain ⟨V,δ,hf⟩ := profile_flight hε hη hc ht hr c hν rfl
  obtain ⟨B,M,h⟩ := Batch.extract ho ht hr
  exact ⟨B.center,n,_,hν,profile_full hε hη hc c.rep,h.system hf hc c,
    h.aligned hf hc c,h.nonzero hf hc c⟩

def Exclusion (d : ℝ) :=
  ∀ W : Window, Small fun ε η => ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
    ∀ s n A, ¬ History ε η (edgeRate ε Φ T) T s Φ n A

theorem Exclusion.no_histories (h : Exclusion d) : NoHistories d := by
  intro W
  refine (h W).imp ?_
  intro ε η _ _ he hε hη Φ T hp hv ho
  obtain ⟨s,n,A,ha⟩ := history_of_obstruction hε hη hp hv ho
  exact he Φ T hp s n A ha

theorem reduction (hn : NearRigidityGoal) (hh : ∀ d : ℝ, floorS d < sLow → Exclusion d) :
    Classification ∧ Stability :=
  reduce_to_histories hn fun d hs => (hh d hs).no_histories

end PastFlow

end Attract

end PeriodicFronts
