module
public import Solutions.ShiftSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The same displacement coefficient in the infinitesimal response and the centering law
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)

theorem diagonal_product (f : Shape) (w : ℝ → ℝ) (v : ℝ) :
    CenterLaw.product f w v v = sqMean f w 1 v := by
  simp only [CenterLaw.product,sqMean,pow_two]
  rfl

include hf hw

theorem dilation_offset (hx : x ∈ levels) (hp : 0 < p) :
    dilation f w p x = offset f w (velocity f w x p) (velocity f w x p) := by
  rw [dilation_eq hf hw hx hp,offset,CenterLaw.effective,diagonal_product,
    mean_velocity hf hw (levels_open hx) hp,← velocity_norm hf hw,← mul_assoc,
    mul_div_mul_right _ _ (div_pos (hf.travel_pos hw) width_pos).ne']

theorem dilation_bounds (hx : x ∈ levels) (hp : 0 < p) :
    dilation f w p x / Sweep.reach f ∈ Icc (0:ℝ) (52191/100000) := by
  rw [dilation_offset hf hw hx hp]
  exact take_bounds hf hw hx hp hp

theorem speed_take (hx : x ∈ levels) :
    CenterLaw.speedAt d f w x = low f x +
      takeUp f w x (press f w x) (center d f w) * Sweep.reach f := by
  rw [CenterLaw.speedAt,comparison,takeUp,div_mul_cancel₀ _ (reach_pos hf).ne',
    recover_low hf hw hx,offset,add_sub_cancel]

theorem weight_take (hx : x ∈ levels) :
    CenterLaw.weight d f w x =
      (TrialFlow.trial d f w).factor x (center d f w) *
        (low f x + takeUp f w x (press f w x) (center d f w) * Sweep.reach f) /
          CenterLaw.totalMass d f w := by
  rw [CenterLaw.weight,CenterLaw.density,speed_take hf hw hx]

end ShiftMode

end PeriodicFronts
