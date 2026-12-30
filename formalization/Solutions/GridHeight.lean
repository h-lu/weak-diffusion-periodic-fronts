module
public import Solutions.GridTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational majorant for each separation height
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
variable {i j n o e g₀ : ℕ}

def height (n i j : ℕ) :=
  upDiv (n + 4*j + upMul i i) (4*i)

theorem height_aux (h : x+4*t+p^2 ≤ H*(4*p)) :
    x/4+t ≤ H^2 := by
  linarith only [h,sq_nonneg (2*H-p)]

theorem height_ok (hi : 0 < i) (n j : ℕ) :
    val n/4+val j ≤ val (height n i j)^2 := by
  have hp := pos hi
  apply height_aux (p := val i)
  have he := hi_div (n+4*j+upMul i i) (4*i)
  rw [add,add,factor,factor,Nat.cast_ofNat] at he
  have hh := (div_le_iff₀ (by positivity : 0 < 4*val i)).mp he
  rw [height]
  linarith only [hh,hi_mul i i]

def capResponse (a c i j : ℕ) := min a (upMul c (response i j))

theorem cap_response (a c i j : ℕ) :
    min (val a) (val c*RationalResponse.factor (val i) (val j)) ≤ val (capResponse a c i j) := by
  rw [capResponse,min_eq]
  exact min_le_min le_rfl (mul_high (RationalResponse.factor_pos (nn i) (nn j)).le
    le_rfl (response_up _ _))

end Grid

end PeriodicFronts
