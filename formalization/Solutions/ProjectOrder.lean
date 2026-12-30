module
public import Solutions.ProjectSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Order on the inner interval imposed by the closest pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem project_fixed (hc : center d f w ∈ press f w '' Icc 0 (f.z sLow)) :
    project d f w = center d f w := by
  obtain ⟨x,hx,he⟩ := hc
  have h := (project_spec hf hw).2 x hx
  rw [he,sub_self,abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem project_above (hp : center d f w < project d f w)
    (hx : x ∈ Icc 0 (f.z sLow)) : project d f w ≤ press f w x := by
  obtain ⟨y,hy,he⟩ := (project_spec hf hw).1
  have hc := (press_cont hf hw).mono (short_closed (hf.level low_band))
  have hl : center d f w < press f w x := by
    by_contra! hh
    have ha := isPreconnected_Icc.intermediate_value hx hy hc
      (show center d f w ∈ Icc (press f w x) (press f w y) from ⟨hh,hp.le.trans_eq he.symm⟩)
    exact hp.ne' (project_fixed hf hw ha)
  have hh := (project_spec hf hw).2 x hx
  rwa [abs_of_pos (sub_pos.mpr hp),abs_of_pos (sub_pos.mpr hl),sub_le_sub_iff_right] at hh

theorem project_below (hp : project d f w < center d f w)
    (hx : x ∈ Icc 0 (f.z sLow)) : press f w x ≤ project d f w := by
  obtain ⟨y,hy,he⟩ := (project_spec hf hw).1
  have hc := (press_cont hf hw).mono (short_closed (hf.level low_band))
  have hl : press f w x < center d f w := by
    by_contra! hh
    have ha := isPreconnected_Icc.intermediate_value hy hx hc
      (show center d f w ∈ Icc (press f w y) (press f w x) from ⟨he.trans_le hp.le,hh⟩)
    exact hp.ne (project_fixed hf hw ha)
  have hh := (project_spec hf hw).2 x hx
  rw [abs_of_neg (sub_neg.mpr hp),abs_of_neg (sub_neg.mpr hl)] at hh
  linarith only [hh]

theorem project_floor (h : ∀ y ∈ levels, 1/C ≤ press f w y) : 1/C ≤ project d f w := by
  obtain ⟨x,hx,he⟩ := (project_spec hf hw).1
  exact (h _ (short_closed (hf.level low_band) hx)).trans_eq he

end CutCost

end PeriodicFronts
