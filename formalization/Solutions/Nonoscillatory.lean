module
public import Solutions.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two nonperiodic regimes of the exact classification
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

/-- Once the middle alternative is removed, every nonsingleton physical
limit set contains a complete alternating solution. -/
theorem settled_or_alternating (d : ℝ) :
    ∃ W : Window, Small fun ε η =>
      ∀ U : Evolution d, Dynamics ε η U → ∀ q : D d,
      Settled ε η U q ∨
      (floorS d < sLow ∧ ∃ Y : ℝ → X d, Alternating W ε η Y ∧ range Y ⊆ omega U q) := by
  obtain ⟨W,hW⟩ := itinerary_goal d
  refine ⟨W,?_⟩
  rcases le_or_gt sZero (floorS d) with hl|hl
  · exact compression_small.imp fun _ _ hε hη h _ hu q =>
      .inl (hu.large_floor hε hη hl h q)
  apply small_iff.mpr
  filter_upwards [hW.ev,(middle_small hl).ev,(W.small _ (middleTol_pos hl)).ev]
    with z hi hm he
  intro U hu q
  rcases hi U hu q with hs|⟨_,hh⟩|ha
  · exact .inl hs
  · exact .inl (hm U hu q _ he.2.le hh)
  exact .inr ha

theorem classification_nonoscillatory (d : ℝ) (hS : sLow ≤ floorS d) :
    ClassificationAt d := by
  obtain ⟨_,hs⟩ := settled_or_alternating d
  obtain ⟨c,hc,hcount⟩ := equilibrium_counts d
  obtain ⟨a,b,ha,hb,hh⟩ := hs
  refine ⟨min a c,b,lt_min ha hc,hb,?_,fun h => (hS.not_gt h).elim⟩
  intro ε η he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he.2.1
  have h := dynamics d he.1 he.2.2.1
  have hr := hh ε η ⟨he.1,h₁,he.2.2⟩ _ h
  have hu := fun q => (hr q).resolve_right fun ha => hS.not_gt ha.1
  have hn := h.no_orbit hu
  have heq := hcount ε ⟨he.1,h₂⟩ η he.2.2.1
  exact ⟨_,h.1.1,⟨fun hf => (hS.not_gt hf).elim,fun _ hl => ⟨heq.2.1 hS hl,hn⟩,
    fun hl => ⟨heq.2.2 hl,hn⟩⟩,fun q => .inl ((hu q).converges h),
      fun Φ hp => (hn Φ hp).elim⟩

theorem classification_low_floor_iff :
    Classification ↔ ∀ d : ℝ, floorS d < sLow → ClassificationAt d := by
  rw [classification_at]
  exact ⟨fun h d _ => h d, fun h d => (lt_or_ge (floorS d) sLow).elim
    (h d) (classification_nonoscillatory d)⟩

end PeriodicFronts

