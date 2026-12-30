module
public import Solutions.GridHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One grid panel supplies both integral bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}

def variation (top slope i j : ℕ) := height top slope (tilt i j)

def interior (top slope sc cap rate i j : ℕ) :=
  upMul (j-i) (upMul (variation top slope i j)
    (capResponse cap rate (radial sc j) (gainDown (massArg j))))

def primitive (sc rate i j : ℕ) :=
  upMul (j-i) (upMul rate (response (radial sc j) (radial sc j)))

theorem interior_up (hi' : i ≤ j) (top slope sc cap rate : ℕ) :
    (val j-val i)*(val (variation top slope i j) *
      min (val cap) (val rate*RationalResponse.factor
        (val (radial sc j)) (val (gainDown (massArg j))))) ≤
      val (interior top slope sc cap rate i j) := by
  have hh := le_min (nn cap) (mul_nonneg (nn rate)
    (RationalResponse.factor_pos (nn (radial sc j)) (nn (gainDown (massArg j)))).le)
  exact mul_high (mul_nonneg (nn _) hh) (sub hi').ge
    (mul_high hh le_rfl (cap_response _ _ _ _))

theorem primitive_up (hi' : i ≤ j) (sc rate : ℕ) :
    (val j-val i)*(val rate*RationalResponse.factor (val (radial sc j)) (val (radial sc j))) ≤
      val (primitive sc rate i j) := by
  have hh := (RationalResponse.factor_pos (nn (radial sc j)) (nn (radial sc j))).le
  exact mul_high (mul_nonneg (nn _) hh) (sub hi').ge
    (mul_high hh le_rfl (response_up _ _))

theorem panel (h : Limits d f w (val hi) (val ht) (val sc) (val cap) (val rate))
    (hp : 0 < tangent) (hl : i ≤ j) (hr : j ≤ base) :
    Block d f w (val ht) (val i) (val j)
      (val (interior hi tangent sc cap rate i j)) (val (primitive sc rate i j)) :=
  h.panel (mono hl) ((mono hr).trans_eq one) (nn _) (tilt_bounds i j).1 (tilt_bounds i j).2
    (nn _) (height_ok hp _ _) (nn _) (radial_down sc hr)
    (argument_mem j) (argument_floor j) (nn _) (gain_down _) (interior_up hl _ _ _ _ _)
    (primitive_up hl _ _)

end Grid

end PeriodicFronts
