module
public import Solutions.MassDistanceBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A smooth positive part with derivative between zero and one
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {ε : ℝ}

def smooth (ε x : ℝ) := √((max x 0)^2+ε^2)-ε
def rate (ε x : ℝ) := max x 0 / √((max x 0)^2+ε^2)

theorem radicand (hε : 0 < ε) (x : ℝ) : 0 < (max x 0)^2+ε^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)

theorem smooth_rate (hε : 0 < ε) (x : ℝ) : HasDerivAt (smooth ε) (rate ε x) x := by
  refine ((((cut_square x).add_const (ε^2)).sqrt (radicand hε x).ne').sub_const ε).congr_deriv ?_
  rw [rate,mul_div_mul_left _ _ two_ne_zero]

theorem rate_cont (hε : 0 < ε) : Continuous (rate ε) := by
  have h : Continuous (fun t : ℝ => max t 0) := continuous_id'.sup continuous_const
  exact h.div (((h.pow 2).add continuous_const).sqrt)
    (fun t => (sqrt_pos.mpr (radicand hε t)).ne')

theorem rate_mem (hε : 0 < ε) (x : ℝ) : rate ε x ∈ Icc (0:ℝ) 1 := by
  have hm : 0 ≤ max x 0 := le_max_right _ _
  have hh := sqrt_pos.mpr (radicand hε x)
  refine ⟨div_nonneg hm hh.le,(div_le_one hh).mpr ?_⟩
  exact (le_sqrt hm (radicand hε x).le).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem rate_zero (ε : ℝ) (hx : x ≤ 0) : rate ε x = 0 := by
  simp [rate,max_eq_right hx]

theorem smooth_zero (hε : 0 < ε) (hx : x ≤ 0) : smooth ε x = 0 := by
  simp [smooth,max_eq_right hx,sqrt_sq hε.le]

theorem smooth_mem (hε : 0 < ε) (x : ℝ) : smooth ε x ∈ Icc 0 (max x 0) := by
  have hm : 0 ≤ max x 0 := le_max_right _ _
  rw [smooth,mem_Icc,sub_nonneg,sub_le_iff_le_add]
  refine ⟨(le_sqrt hε.le (radicand hε x).le).mpr (le_add_of_nonneg_left (sq_nonneg _)),
    (sqrt_le_iff.mpr ⟨add_nonneg hm hε.le,?_⟩)⟩
  linarith only [mul_nonneg hm hε.le]

theorem smooth_error (hε : 0 < ε) (x : ℝ) : max x 0 ≤ smooth ε x + ε := by
  rw [smooth,sub_add_cancel]
  exact (le_sqrt (le_max_right _ _) (radicand hε x).le).mpr
    (le_add_of_nonneg_right (sq_nonneg _))

end PowerHardy

end PeriodicFronts
