module
public import Solutions.TwinNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two exact support inequalities and the secant at the active levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem height_sub (t : ℝ) (hx : x ∈ levels) :
    H.height t x = (shapePotential (centered H.Q.Q (H.f t)) x -
      shapePotential (centered H.P.Q t) x)/H.amp := by
  rw [H.height_eq,← potential_sub (h₀.read₂ (H.f t)).reg.smooth.continuousOn
    (h₀.read₁ t).reg.smooth.continuousOn (levels_open hx)]
  rfl

theorem first_sub (t : ℝ) (hx : x ∈ levels) :
    H.first t x = (anchored (centered H.Q.Q (H.f t)) x -
      anchored (centered H.P.Q t) x)/H.amp := by
  rw [H.first_eq,← primitive_sub (h₀.read₂ (H.f t)).reg.smooth.continuousOn
    (h₀.read₁ t).reg.smooth.continuousOn (levels_open hx)]
  rfl

theorem sandwich (ha : 0 < H.amp) (t : ℝ) :
    B (H.P.z t)*(H.nr t+H.height t (H.P.z t)) ≤ H.ns t ∧
    H.ns t ≤ B (H.Q.z (H.f t))*(H.nr t+H.height t (H.Q.z (H.f t))) := by
  have hp := h₀.read₁ t
  have hq := h₀.read₂ (H.f t)
  have h₁ := hp.data.observation
  have h₂ := hq.data.observation
  have h₃ := hp.data.support hp.reg hq.data.level
  have h₄ := hq.data.support hq.reg hp.data.level
  rw [shapeCost_eq _ _ (levels_open hp.data.level)] at h₁ h₄
  rw [shapeCost_eq _ _ (levels_open hq.data.level)] at h₂ h₃
  rw [h₀.height_sub _ hp.data.level,h₀.height_sub _ hq.data.level,nr,ns,ds,dr]
  constructor
  · field_simp
    linarith only [h₁,h₄]
  field_simp
  linarith only [h₂,h₃]

theorem position_gap (ha : 0 < H.amp) (t : ℝ) :
    (shapePosition (centered H.Q.Q (H.f t)) (shift H.Q.Q (H.f t)) (H.P.z t) -
      shapePosition (centered H.Q.Q (H.f t)) (shift H.Q.Q (H.f t)) (H.Q.z (H.f t)))/H.amp =
        H.nr t*H.P.z t+H.first t (H.P.z t) := by
  have hp := h₀.read₁ t
  have hq := h₀.read₂ (H.f t)
  rw [hq.data.crossing,← hp.data.crossing,h₀.first_sub _ hp.data.level,shapePosition,
    shapePosition,nr,dr]
  field_simp
  ring

theorem secant (ha : 0 < H.amp) (t : ℝ) :
    k*|H.nz t| ≤ |H.nr t|+|H.first t (H.P.z t)| := by
  have hp := h₀.read₁ t
  have hq := h₀.read₂ (H.f t)
  refine le_trans (b := |H.nr t*H.P.z t+H.first t (H.P.z t)|) ?_
    ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
  rotate_left
  · rw [abs_mul,abs_of_nonneg hp.data.level.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hp.data.level.2.le
  rw [← h₀.position_gap ha t,nz,abs_div,abs_div,← mul_div_assoc,abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  rcases le_total (H.Q.z (H.f t)) (H.P.z t) with hu|hu
  · rw [abs_sub_comm (H.Q.z _),abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (hq.data.lower_secant hq.reg hq.data.level hp.data.level hu).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr hu),abs_sub_comm]
  exact (hq.data.lower_secant hq.reg hp.data.level hq.data.level hu).trans (le_abs_self _)

theorem nB_le (t : ℝ) : |H.nB t| ≤ 2*|H.nz t| := by
  rw [nB,nz,abs_div,abs_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (B_gap (h₀.read₂ (H.f t)).data.level (h₀.read₁ t).data.level) (abs_nonneg _)

end Good

end Coupling

end Twin

end PeriodicFronts
