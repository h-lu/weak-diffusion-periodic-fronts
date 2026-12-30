module
public import Solutions.FieldTransverse
public import Solutions.BasinEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Category argument in the rough and regular relative topologies
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {Φ : ℝ → X d} {U : Evolution d}

/-- Radius and entry times in this proof depend on the datum. No countable
union of closed sets is asserted to be closed. -/
theorem basin_large (hs : floorS d < sLow) (hε : 0 < ε) (hη : 0 < η)
    (hl : ε < (sLow-floorS d)/10) (hr : η ≤ 1/1120)
    (h : Flow ε η U) (hu : transverse U) (ho : IsOpen (basin U Φ))
    (he : ∀ q : D d, (∃ e ∈ equilibria d ε η, Tendsto (U q) atTop (𝓝 e)) ∨
      q ∈ basin U Φ) : BasinLarge U Φ := by
  let : CompleteSpace (D d) := (baire_goal d).1
  let : CompleteSpace (X d) := (baire_goal d).2.1
  have ha (q : D d) (ht : ∀ N, q ∉ trap U N) : q ∈ basin U Φ := by
    refine (he q).resolve_left ?_
    rintro ⟨e,he',hc⟩
    obtain ⟨N,hN⟩ := captured hs hε hη hl he' hc
    exact ht N hN
  have hd := dense_outside h hε hη hr hu
  have hb : Dense (⋂ N : ℕ, (trap U N)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun N => (closed_trap h N).isOpen_compl)
      (fun N => (hd N).1)
  have hc : Dense (⋂ N : ℕ, (base ⁻¹' trap U N)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun N =>
      ((closed_trap h N).preimage (continuous_base d)).isOpen_compl)
      (fun N => (hd N).2)
  refine ⟨ho,hb.mono ?_,ho.preimage (continuous_base d),hc.mono ?_⟩
  · exact fun q hq => ha q (fun N => mem_iInter.mp hq N)
  · exact fun x hx => ha (base x) (fun N => mem_iInter.mp hx N)

end FieldCone
end PeriodicFronts
