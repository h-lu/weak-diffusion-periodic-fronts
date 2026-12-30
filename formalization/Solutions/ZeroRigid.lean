module
public import Solutions.ClockRigidity
public import Solutions.PastComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Full rigidity at zero mass and reduction at general mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d : ℝ} {G : ℝ → Shape} {w : ℝ → ℝ} {f : Shape}

theorem rigid_limit_iff_clock (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f) :
    RigidLimit d w f ↔ ∀ G, Occurs d G → ∀ t, EqOn (G t).j f.j band := by
  rw [rigid_limit_iff_entire hs hw hf]
  exact forall_congr' fun _ => forall_congr' fun ho => entire_iff_clock hs hw ho hf.1

/-- Both parts of the frozen rigidity conclusion hold in the centred case. -/
theorem zero_rigid (hw : Speed w) (hf : Anchor 0 w f) : RigidLimit 0 w f := by
  have hs : floorS 0 < sLow := by simpa [floorS] using threshold_order.1
  exact (rigid_limit_iff_entire hs hw hf).mpr fun _ ho => zero_entire hw ho hf.1

/-- All legal centred samples have the same limiting potential on bounded
diffusion windows, with convergence of every fixed spatial derivative. -/
theorem zero_tracks (hw : Speed w) (hf : Anchor 0 w f) {W : Window} {A : Sample 0}
    (ha : A.Legal W) : Tracks A (fun _ => f) := by
  have hs : floorS 0 < sLow := by simpa [floorS] using threshold_order.1
  intro k a ha' b hb δ hδ
  by_contra hh
  obtain ⟨i,hi,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨j,hj,G,hG,ht⟩ := averaging_compact 0 hs W _ ((ha.along hi))
  have ho : Occurs 0 G := ⟨hG,W,_,(ha.along hi).along hj,ht⟩
  have ht' : Tracks ((A.along i).along j) (fun _ => f) :=
    ht.congr fun t => ((zero_rigid hw hf).1 G ho t).1
  obtain ⟨n,hn⟩ := (ht' k a ha' b hb δ hδ).exists
  exact hbad (j n) hn

end PeriodicFronts
