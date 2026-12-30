module
public import Solutions.PassLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The scalar inequalities for the fold scale
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

/-- Distance to the fold regularized at the cube root of the relaxation time. -/
def width (ρ x : ℝ) := fold-x+ρ
def lo (m : ℝ) := m/2000

structure Scale (η ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  cube : η = ρ^3

theorem lo_pos (hm : 0 < m) : 0 < lo m := div_pos hm (by norm_num)
theorem lo_one (hm : m ≤ 1) : lo m ≤ 1 := by unfold lo; linarith only [hm]

theorem D_factor (x : ℝ) : D x = 30*(fold-x)*(-fold-x) := by
  unfold D fold
  linear_combination 30*unit_sq

theorem D_fold (hx : x ∈ Icc mark fold) :
    10*(fold-x) ≤ D x ∧ D x ≤ 30*(fold-x) := by
  have hp := sub_nonneg.mpr hx.2
  have he : 1/3 ≤ -fold-x ∧ -fold-x ≤ 1 := by
    unfold mark fold at *
    constructor <;> linarith only [unit_range.1,unit_range.2,hx.1,hx.2]
  rw [D_factor]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left he.1 hp],
    mul_le_of_le_one_right (by positivity) he.2⟩

namespace Scale
variable (hρ : Scale η ρ)
include hρ

theorem relax : 0 < η := hρ.cube.symm ▸ pow_pos hρ.pos 3

theorem width_range (hx : x ∈ Icc mark fold) : ρ ≤ width ρ x ∧ width ρ x ≤ 2 := by
  unfold width
  constructor
  · exact le_add_of_nonneg_left (sub_nonneg.mpr hx.2)
  have hl := hx.1
  unfold mark at hl
  unfold fold
  linarith only [hl,unit_range.2,hρ.small]

theorem width_pos (hx : x ∈ Icc mark fold) : 0 < width ρ x :=
  hρ.pos.trans_le (hρ.width_range hx).1

theorem width_mark : 1/16 ≤ width ρ mark := by
  unfold width mark fold
  linarith only [unit_range.1,hρ.pos]

theorem third (hx : x ∈ Icc mark fold) :
    0 < η/(width ρ x)^2 ∧ η/(width ρ x)^2 ≤ width ρ x := by
  have hp := hρ.width_pos hx
  refine ⟨div_pos hρ.relax (sq_pos_of_pos hp),?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hp),hρ.cube,← pow_succ']
  exact pow_le_pow_left₀ hρ.pos.le (hρ.width_range hx).1 _

theorem low_sign (hm : 0 < m) (hu : m ≤ 1) (hx : x ∈ Icc mark fold) (hv : m ≤ v) :
    0 < 5*width ρ x*v - lo m*D x - (lo m)^2*(η/(width ρ x)^2) := by
  have hp := hρ.width_pos hx
  have hh : D x ≤ 30*width ρ x := by
    unfold width
    linarith only [(D_fold hx).2,hρ.pos]
  have hl := mul_le_mul (show lo m ^2 ≤ lo m from by rw [sq]; exact mul_le_of_le_one_right (lo_pos hm).le (lo_one hu))
    (hρ.third hx).2 (hρ.third hx).1.le (lo_pos hm).le
  have hd := mul_le_mul_of_nonneg_left hh (lo_pos hm).le
  unfold lo at hd hl ⊢
  linarith only [hl,hd,mul_le_mul_of_nonneg_left hv hp.le,mul_pos hp hm]

theorem high_sign (hx : x ∈ Icc mark fold) (hv : v ≤ 20) :
    5*width ρ x*v - 200*D x - 200^2*(η/(width ρ x)^2) < 0 := by
  have hp := hρ.width_pos hx
  have hh := mul_le_mul_of_nonneg_left hv hp.le
  have hd := (D_fold hx).1
  rcases le_total ρ (fold-x) with h|h
  · have he : width ρ x ≤ 2*(fold-x) := by unfold width; linarith only [h]
    linarith only [he,hd,hh,hp,(hρ.third hx).1]
  have he : width ρ x ≤ 2*ρ := by unfold width; linarith only [h]
  have hr : ρ/4 ≤ η/(width ρ x)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hp),hρ.cube]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2) hρ.pos.le]
  linarith only [he,hd,hh,hρ.pos,hr,hx.2]

end Scale

end Passage

end PeriodicFronts
