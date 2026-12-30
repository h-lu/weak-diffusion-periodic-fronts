module
public import Solutions.StrongDuhamel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A short-time upper bound for the full jet on the physical trajectories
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

variable {B : ℝ}

def shiftFlow (hε : 0 < ε) (hη : 0 < η) (p : X d) :=
  ambientFlow hε hη (base p).val

theorem flow_gap (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t) (p q : X d) :
    (fun x => sweep (kernel ε t) (deltaN p q) x +
      driftDiff ε t (shiftFlow hε hη p) (shiftFlow hε hη q) x) =ᵐ[volume]
      deltaN (evolveX hε hη (base p) t) (evolveX hε hη (base q) t) := by
  have he := (positive_evolve hε hη p).delta (positive_evolve hε hη q) ht
  have hs := sweep_sub_ae (heat_int hε ht) (density_measurable (base p))
    (density_measurable (base q)) (data_abs _) (data_abs _)
  refine EventuallyEq.trans (Eventually.of_forall ?_) he
  intro x
  unfold deltaN
  rw [hs]
  change _ + (_ - _) = _ + _ - (_ + _)
  exact sub_add_sub_comm _ _ _ _

theorem shift_ambient (hε : 0 < ε) (hη : 0 < η) (p : X d) (ht : 0 ≤ t) :
    (base (evolveX hε hη (base p) t)).val = shiftFlow hε hη p t := by
  rw [evolveX_base_nonneg hε hη p ht]
  rfl

theorem physical_drift (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hb : FluxBound Φ B) (hB : 0 < B) (ht : 0 < t)
    (hd : D ≤ 1) (hn : ∀ r ∈ Ioo (0:ℝ) t, dist (evolveX hε hη (base p) r) (Φ (s+r)) ≤ D) :
    Orders (driftDiff ε t (shiftFlow hε hη p) (shiftFlow hε hη (Φ s)))
      (shortCost ε t*(B*D)) := by
  have ha (q : X d) : ContinuousOn (shiftFlow hε hη q) (Icc 0 t) :=
    (ambientFlow_segment hε hη _ ht.le).1
  apply drift_orders hε ht (ha _) (ha _)
  intro r hr
  have hp := positive_evolve hε hη p
  have hi := (hb _ _ ((hn r hr).trans hd) _ (hp.reg.contDiff hr.1) (hp.ae r hr.1)).weaken
    (mul_le_mul_of_nonneg_left (hn r hr) hB.le)
  have he := signal_orders hε (sub_pos.mpr hr.2) hi
  rw [← evolveX_complete hε hη hc.1 s hr.1.le,shift_ambient hε hη p hr.1.le,
    shift_ambient hε hη (Φ s) hr.1.le] at he
  exact he

theorem jet_update (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hb : FluxBound Φ B) (hB : 0 < B) (ht : 0 < t)
    (hd : D ≤ 1) (hn : ∀ r ∈ Ioo (0:ℝ) t, dist (evolveX hε hη (base p) r) (Φ (s+r)) ≤ D)
    (hh : Orders (sweep (kernel ε t) (deltaN p (Φ s))) H) :
    dist (jet (evolveX hε hη (base p) t)) (jet (Φ (s+t))) ≤ 3*(H+shortCost ε t*(B*D)) := by
  have hi := physical_drift hε hη hc hb hB ht hd hn
  have he := (hh.add hi).jet_bound (flow_gap hε hη ht p (Φ s))
  rw [evolveX_complete hε hη hc.1 s ht.le] at he
  exact he

end Strong

end Attract

end PeriodicFronts
