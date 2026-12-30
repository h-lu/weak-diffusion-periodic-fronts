module
public import Solutions.RadialIntegral
public import ProofInterfaces.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The weighted norm and the centered data at one time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

/-- An even continuous slice with the exact moment and norm hypotheses. -/
structure Slice (α : ℝ) (g : ℝ → ℝ) : Prop where
  centered : Centered g
  finite : SizeFinite α g
  cont : ContinuousOn g openLevels
  even : ∀ x ∈ levels, g (-x) = g x

/-- The density in the stretched coordinate. -/
def density (g : ℝ → ℝ) (y : ℝ) := B y * g y

def mass (α : ℝ) (g : ℝ → ℝ) := ∫ y in levels, (1-y)^α * |g y|

theorem weight_pos (α : ℝ) (hy : y ∈ levels) : 0 < (1-y)^α :=
  Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _

theorem mass_nonneg (α : ℝ) (g : ℝ → ℝ) : 0 ≤ mass α g :=
  setIntegral_nonneg measurableSet_Ico fun y hy =>
    mul_nonneg (weight_pos α hy).le (abs_nonneg _)

theorem sup_nonneg (h : SizeFinite α g) : 0 ≤ sSup (levelSup α g '' levels) :=
  le_trans (mul_nonneg (weight_pos α zero_level).le (abs_nonneg (B 0*g 0)))
    (le_csSup h.2 (mem_image_of_mem (levelSup α g) zero_level))

theorem mass_bound (h : SizeFinite α g) : mass α g ≤ levelSize α g :=
  le_add_of_nonneg_right (sup_nonneg h)

theorem size_nonneg (h : SizeFinite α g) : 0 ≤ levelSize α g :=
  (mass_nonneg _ _).trans (mass_bound h)

theorem density_bound (h : SizeFinite α g) (hy : y ∈ levels) :
    (1-y)^α * |density g y| ≤ levelSize α g :=
  (le_csSup h.2 (mem_image_of_mem (levelSup α g) hy)).trans
    (le_add_of_nonneg_left (mass_nonneg α g))

theorem partial_mass (h : SizeFinite α g) {S : Set ℝ} (hi : S ⊆ levels) :
    (∫ y in S, (1-y)^α * |g y|) ≤ levelSize α g := by
  apply le_trans _ (mass_bound h)
  apply setIntegral_mono_set h.1 _ (Eventually.of_forall fun _ hx => hi hx)
  exact (ae_restrict_mem (show MeasurableSet levels from measurableSet_Ico)).mono
    fun y hy => mul_nonneg (weight_pos α hy).le (abs_nonneg _)

theorem even_open (he : ∀ y ∈ levels, g (-y) = g y) (hx : x ∈ openLevels) :
    g (-x) = g x := by
  rcases le_total 0 x with h|h
  · exact he x ⟨h,hx.2⟩
  have hi : -x ∈ levels := ⟨neg_nonneg.mpr h,neg_lt.mp hx.1⟩
  simpa only [neg_neg] using (he _ hi).symm

theorem density_cont (hg : ContinuousOn g openLevels) : ContinuousOn (density g) openLevels :=
  B_cont.continuousOn.mul hg

end Mix

end PeriodicFronts
