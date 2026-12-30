module
public import Solutions.NearComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Past comparison for every admissible mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

/-- The spread estimate and the low-mass estimate meet at the same gap cut. -/
theorem anchor_past {d : ℝ} {w : ℝ → ℝ} {f : Shape}
    (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f)
    {h g : ℝ → ℝ → ℝ} (hp : Past f w h g)
    {t y : ℝ} (ht : t ∈ Iic (0:ℝ)) (hy : y ∈ levels) : h t y = 0 := by
  have hr : Reset.Region d f := by
    rcases le_total (gap d) (5/3) with hn|hg
    · exact Or.inl ⟨div_pos (sub_pos.mpr hs) width_pos,hn⟩
    exact Or.inr (Reset.far_span hf hs hw hg)
  obtain ⟨_,hv⟩ := Reset.law_of_region hf.valid hw hr
  exact hv.past_zero hp ht hy

/-- The remaining assertion in RigidLimit is the comparison of entire
time-dependent limits with the stationary shape. -/
theorem rigid_limit_iff_entire {d : ℝ} {w : ℝ → ℝ} {f : Shape}
    (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f) :
    RigidLimit d w f ↔ ∀ G, Occurs d G → ∀ t : ℝ, SameShape (G t) f :=
  ⟨And.left,fun h => ⟨h,fun _ _ hp _ ht _ hy => anchor_past hs hw hf hp ht hy⟩⟩

end PeriodicFronts
