module
public import Solutions.ShareIntegrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Separate affine estimates for the two signs of the response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShareBound
open TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def charge (a b C H X x : ℝ) :=
  a*posRate H X x + b*negRate H X x + C*(40/21*x)

def slopeCost (a b C H X : ℝ) :=
  max 0 (charge a b C H X 1 - charge a b C H X 0)

def upper (a b C H X x : ℝ) :=
  charge a b C H X 0 + slopeCost a b C H X*x

theorem slope_nonneg (a b C H X : ℝ) : 0 ≤ slopeCost a b C H X :=
  le_max_left _ _

theorem upper_mono (a b C H X : ℝ) (h : x ≤ y) :
    upper a b C H X x ≤ upper a b C H X y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h (slope_nonneg _ _ _ _ _))

theorem charge_le (a b C H X : ℝ) (hx : 0 ≤ x) :
    charge a b C H X x ≤ upper a b C H X x := by
  have hh := mul_le_mul_of_nonneg_right (show
    charge a b C H X 1 - charge a b C H X 0 ≤ slopeCost a b C H X from le_max_right _ _) hx
  unfold upper
  unfold charge posRate negRate at *
  linarith only [hh]

theorem assemble {R F L : ℝ}
    (ha : F ≤ a*posRate H X x*m) (hb : L ≤ b*negRate H X x*m)
    (hx : 0 ≤ x) (hm : 525/1000 < m) (hc : 0 ≤ C) (hk : k ≤ C)
    (he : R*m = F+L+x*k) : R ≤ upper a b C H X x := by
  apply le_trans _ (charge_le a b C H X hx)
  apply le_of_mul_le_mul_right _ (show 0 < m by linarith only [hm])
  unfold charge
  linarith only [ha,hb,he,mul_le_mul_of_nonneg_left hk hx,
    mul_le_mul_of_nonneg_left hm.le (mul_nonneg hx hc)]

end ShareBound

end PeriodicFronts
