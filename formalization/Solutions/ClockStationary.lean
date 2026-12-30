module
public import Solutions.ZeroRigid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reducing nonlinear rigidity to time independence of a single observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d : ℝ} {G : ℝ → Shape} {w : ℝ → ℝ} {f : Shape}

theorem Plan.Occurs.translate (ho : Occurs d G) (r : ℝ) :
    Occurs d (fun t => G (r+t)) := by
  obtain ⟨hv,W,A,hl,ht⟩ := ho
  let Z : Sample d := {A with origin := fun i => A.origin i + r / A.ε i}
  have he (i : ℕ) (t : ℝ) : Z.M i t = A.M i (r+t) := by
    funext y
    simp only [Z,Sample.M,add_div,add_assoc]
  refine ⟨fun t => hv _,W,Z,hl,?_⟩
  intro n a ha b hb δ hδ
  have hp := add_pos_of_nonneg_of_pos (abs_nonneg r) ha
  filter_upwards [ht n _ hp b hb δ hδ] with i hi t hτ y hy
  rw [he]
  exact hi (r+t) (abs_le.mp ((abs_add_le _ _).trans
    (add_le_add le_rfl (abs_le.mpr hτ)))) y hy

theorem clock_stationary (hs : floorS d < sLow) (hw : Speed w) (ho : Occurs d G)
    (hc : ∀ t, EqOn (G t).j (G 0).j band) :
    (∀ t, SameShape (G t) (G 0)) ∧ Anchor d w (G 0) := by
  have hh (r : ℝ) : SameShape (G r) (G 0) := by
    have he := (entire_iff_clock hs hw (ho.translate r) ho).mpr
      (fun t => (hc (r+t)).trans (hc t).symm) 0
    simpa only [add_zero] using he
  obtain ⟨hv,W,A,hl,ht⟩ := ho
  have he : Occurs d (fun _ => G 0) :=
    ⟨fun _ => hv 0,W,A,hl,ht.congr (fun t => (hh t).1)⟩
  exact ⟨hh,he.anchor hs hw⟩

/-- No comparison of two a priori different stationary clocks is needed. -/
theorem rigid_iff_stationary_clock (hs : floorS d < sLow) (hw : Speed w)
    (hf : Anchor d w f) :
    RigidLimit d w f ↔ ∀ G, Occurs d G → ∀ t, EqOn (G t).j (G 0).j band := by
  rw [rigid_limit_iff_entire hs hw hf]
  constructor
  · exact fun h G ho t => (h G ho t).jac.trans (h G ho 0).jac.symm
  intro h G ho t
  obtain ⟨he,hg⟩ := clock_stationary hs hw ho (h G ho)
  exact (he t).trans (hg.unique hs hw hf)

end PeriodicFronts
