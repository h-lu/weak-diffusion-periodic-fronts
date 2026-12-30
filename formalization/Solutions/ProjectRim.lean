module
public import Solutions.ProjectOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise cost of a pressure excursion on the exterior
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

theorem excursion (hx : x ∈ Ico (f.z sLow) 1) (hp : 0 < p) (hpq : p ≤ q)
    (hC : 0 < C) (h : 1/C ≤ p) (ht : 0 ≤ t) (htq : t ≤ q) (l : ℝ) :
    (1+f.z sLow)*min l (1-x)*(t*(velocity f w x p - velocity f w x q)) ≤ C*(q-p) := by
  have hy := outer_mem hf hx
  have hq := hp.trans_le hpq
  have hz := add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1
  have hv := (velocity_anti hf hw (levels_open hy)).antitoneOn hp hq hpq
  have ha : (1+f.z sLow)*min l (1-x) ≤ B x := by
    rw [Green.B_split,mul_comm (1+_)]
    exact mul_le_mul (min_le_right _ _) (by linarith only [hx.1]) hz.le (sub_nonneg.mpr hx.2.le)
  have hb : (1+f.z sLow)*min l (1-x)*t ≤ B x * q :=
    mul_le_mul ha htq ht (B_pos (levels_open hy)).le
  have hc : 1/p ≤ C := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using (div_le_iff₀ hC).mp h)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hv)).trans ?_
  rw [mul_comm (B x),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (velocity_secant hf hw hy hp hpq) hq.le).trans ?_
  rw [show q*(1/p-1/q) = 1/p*(q-p) by field_simp]
  exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hpq)

def tilt (d : ℝ) (f : Shape) (w : ℝ → ℝ) (l x : ℝ) :=
  min l (1-x) * (project d f w * low f x - center d f w * comparison d f w x)

variable (hn : Near d)
include hn

theorem tilt_upper (hx : x ∈ levels) (hl : 0 ≤ l) (hp : center d f w ≤ project d f w) :
    tilt d f w l x ≤ min l (1-x) *
      (project d f w * (low f x - velocity f w x (project d f w))) := by
  rw [tilt,comparison,mul_sub (project _ _ _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (scaled_anti hf hw hx (center_pos hn hf hw) hp) _) (le_min hl (sub_nonneg.mpr hx.2.le))

omit hn in
theorem tilt_lower (hx : x ∈ levels) (hl : 0 ≤ l) (hp : project d f w ≤ center d f w) :
    -tilt d f w l x ≤ min l (1-x) *
      (project d f w * (velocity f w x (project d f w) - low f x)) := by
  rw [tilt,comparison,← mul_neg,neg_sub,mul_sub (project _ _ _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (scaled_anti hf hw hx (project_pos hf hw) hp) _) (le_min hl (sub_nonneg.mpr hx.2.le))

end CutCost

end PeriodicFronts
