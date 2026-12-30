module
public import Solutions.MassDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exact decomposition of the distance between crossings
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem ordered :
    let z := f.z sLow
    let y := pivot d f w
    let p := project d f w
    let c := center d f w
    (c ≤ p ∧ y ≤ z ∧ scaledMass d ≤ content f w p z) ∨
      (p ≤ c ∧ z ≤ y ∧ content f w p z ≤ scaledMass d) := by
  rcases lt_trichotomy (center d f w) (project d f w) with hp|hp|hp
  · exact Or.inl ⟨hp.le,order_above hn hf hw hp⟩
  · have hi := (content_inc hf hw (project_pos hf hw)).monotoneOn
    have he := pivot_content hn hf hw
    rw [hp] at he
    rcases le_total (pivot d f w) (f.z sLow) with hz|hz
    · exact Or.inl ⟨hp.le,hz,he.ge.trans (hi (levels_open (pivot_mem hn hf hw))
        (levels_open (hf.level low_band)) hz)⟩
    exact Or.inr ⟨hp.ge,hz,(hi (levels_open (hf.level low_band))
      (levels_open (pivot_mem hn hf hw)) hz).trans he.le⟩
  exact Or.inr ⟨hp.le,order_below hn hf hw hp⟩

theorem split :
    let z := f.z sLow
    let y := pivot d f w
    let p := project d f w
    let c := center d f w
    |distance z - distance y| = scaledMass d * |p-c| + mismatch d f w +
      |defect f w p z - defect f w c y| := by
  have hz := hf.level low_band
  have hy := pivot_mem hn hf hw
  dsimp only
  rw [mismatch]
  rcases ordered hn hf hw with ⟨hp,h,hi⟩|⟨hp,h,hi⟩
  · have hd := monotone hf hw hy hz h (center_pos hn hf hw) hp
    rw [abs_of_nonneg (sub_nonneg.mpr (Reset.distance_inc.monotoneOn hy hz h)),
      abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hi),
      abs_of_nonneg (sub_nonneg.mpr hd),defect,defect,pivot_content hn hf hw]
    ring
  have hd := monotone hf hw hz hy h (project_pos hf hw) hp
  rw [abs_of_nonpos (sub_nonpos.mpr (Reset.distance_inc.monotoneOn hz hy h)),
    abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (sub_nonpos.mpr hi),
    abs_of_nonpos (sub_nonpos.mpr hd),defect,defect,pivot_content hn hf hw]
  ring

theorem limit :
    scaledMass d * |project d f w - center d f w| + mismatch d f w ≤
      |distance (f.z sLow)-distance (pivot d f w)| := by
  rw [split hn hf hw]
  exact le_add_of_nonneg_right (abs_nonneg _)

end MassDistance

end PeriodicFronts
