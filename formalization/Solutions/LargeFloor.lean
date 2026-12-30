module
public import Solutions.OneSided
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.2 for S ≥ sZero, including the boundary

No upper bound on the positive relaxation parameter is needed here.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η : ℝ} {U : Evolution d} {q : D d}

/-- The part of the frozen classification under the quantifier over d. -/
def ClassificationAt (d : ℝ) : Prop :=
  ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
    (∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d,
      WellPosed ε η U ∧ Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U) ∧
    (floorS d < sLow → PeriodLimit d)

theorem classification_at : Classification ↔ ∀ d : ℝ, ClassificationAt d := Iff.rfl

theorem Plan.Settled.converges (hs : Settled ε η U q) (h : Dynamics ε η U) :
    ∃ x ∈ equilibria d ε η, Tendsto (U q) atTop (𝓝 x) := by
  obtain ⟨x,hx,he⟩ := hs
  exact ⟨x,hx,omega_singleton (h.2 q).1 he⟩

theorem Plan.Dynamics.no_orbit (h : Dynamics ε η U)
    (hs : ∀ q, Settled ε η U q) (Φ : ℝ → X d) : ¬ Orbit ε η Φ := by
  rintro ⟨hp,t,u,htu⟩
  obtain ⟨x,_,he⟩ := hs (base (Φ 0))
  rw [h.1.omega_periodic hp] at he
  have he' (s : ℝ) : Φ s = x := mem_singleton_iff.mp (he ▸ mem_range_self s)
  exact htu ((he' _).trans (he' _).symm)

theorem Plan.Dynamics.large_floor (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hS : sZero ≤ floorS d) (hsmall : 5*(4*ε/7) < (-eL)^3) (q : D d) :
    Settled ε η U q :=
  (h.left_or_middle hε hη (threshold_order.2.1.le.trans hS) hsmall q).resolve_right
    (fun he => hS.not_gt he.1)

theorem large_floor_quadrant (hS : sZero ≤ floorS d) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε ∈ Ioo (0 : ℝ) a, ∀ η : ℝ, 0 < η →
      ∃ U : Evolution d, WellPosed ε η U ∧ Counts d ε η ∧
        Alternative ε η U ∧ OrbitProperties ε η U := by
  obtain ⟨b,hb,hb'⟩ := equilibrium_counts d
  have h₀ := neg_pos.mpr outer_signs.1
  refine ⟨min b ((-eL)^3 / 4),lt_min hb (by positivity),?_⟩
  intro ε he η hη
  have h := dynamics d he.1 hη
  have hs := h.large_floor he.1 hη hS (by linarith [(lt_min_iff.mp he.2).2,he.1])
  have hn := h.no_orbit hs
  refine ⟨_,h.1.1,⟨?_,?_,?_⟩,fun q => .inl ((hs q).converges h),fun Φ hp => (hn Φ hp).elim⟩
  · intro hf
    exact False.elim (hS.not_gt (hf.trans threshold_order.2.1))
  · exact fun _ hf => False.elim (hS.not_gt hf)
  exact fun _ => ⟨(hb' ε ⟨he.1,(lt_min_iff.mp he.2).1⟩ η hη).2.2 hS,hn⟩

theorem classification_large_floor (d : ℝ) (hS : sZero ≤ floorS d) :
    ClassificationAt d := by
  obtain ⟨a,ha,hh⟩ := large_floor_quadrant hS
  exact ⟨a,1,ha,one_pos,fun ε η he => hh ε ⟨he.1,he.2.1⟩ η he.2.2.1,
    fun hf => False.elim (hS.not_gt (hf.trans threshold_order.2.1))⟩

end PeriodicFronts
