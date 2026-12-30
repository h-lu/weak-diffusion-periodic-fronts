module
public import Solutions.ShellRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine lower supports of the rescaled polynomial
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def slopeA (l r : ℝ) := 19/80*l-r
def slopeB (l r : ℝ) := 27/625*l^2-19/80*l*r
def slopeC (l r : ℝ) := 1/200*l^3*(1-r)-27/625*l^2*r

structure Supports (l r a b c : ℝ) : Prop where
  quad : 0 ≤ b
  cube : 0 ≤ c
  first : a ≤ slopeA l r
  second : a+b ≤ slopeA l r + slopeB l r
  third : a+b+c ≤ slopeA l r + slopeB l r + slopeC l r

def base (b c s : ℝ) := 1-b*s^2-2*c*s^3
def slope (a b c s : ℝ) := a+2*b*s+3*c*s^2

theorem Supports.floor (h : Supports l r a b c) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ht : t ∈ Icc (0:ℝ) 1) :
    1+a*t+b*t^2+c*t^3 ≤ (1-r*t) * poly (l*t) := by
  have he := sub_nonneg.mpr ht.2
  have ha := mul_le_mul_of_nonneg_right h.first (mul_nonneg ht.1 he)
  have hb := mul_le_mul_of_nonneg_right h.second (mul_nonneg (sq_nonneg t) he)
  have hc := mul_le_mul_of_nonneg_right h.third (pow_nonneg ht.1 3)
  have hd := mul_nonneg (mul_nonneg hr (pow_nonneg hl 3)) (mul_nonneg (pow_nonneg ht.1 3) he)
  unfold poly
  unfold slopeA at ha hb hc
  unfold slopeB at hb hc
  unfold slopeC at hc
  linarith only [ha,hb,hc,hd]

theorem Supports.affine (h : Supports l r a b c) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    base b c s + slope a b c s * t ≤ (1-r*t)*poly (l*t) := by
  refine le_trans ?_ (h.floor hl hr ht)
  unfold base slope
  have hu := add_nonneg ht.1 (mul_nonneg zero_le_two hs)
  linarith only [mul_nonneg h.quad (sq_nonneg (t-s)),
    mul_nonneg h.cube (mul_nonneg (sq_nonneg (t-s)) hu)]

end ShellBound

end PeriodicFronts
