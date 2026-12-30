module
public import Solutions.ShellTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Elementary data for the cap comparison test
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

def line (a b c s x : ℝ) := base b c s + slope a b c s * x

def area (a b c s x y : ℝ) := (y-x)/(line a b c s x * line a b c s y)

structure Slice (a b c s x y : ℝ) : Prop where
  touch : 0 ≤ s
  left : 0 < line a b c s x
  right : 0 < line a b c s y

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem slice_bound (hp : 0 < p) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hl : 0 ≤ l) (h : l ≤ p*ρ*(2-ρ)*Sweep.reach f)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : ρ ≤ 4*r-2*r^2)
    (hs : Supports l r a b c) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (ht : Slice a b c s x y) :
    p * (mass f w p (ρ*y) - mass f w p (ρ*x)) ≤ ρ * area a b c s x y := by
  refine segment hf hw hp hρ hx hy hxy (u := base b c s) (v := slope a b c s)
    ht.left ht.right ?_
  intro t hu
  have hi : t ∈ Icc (0:ℝ) 1 := ⟨hx.trans hu.1,hu.2.trans hy⟩
  exact rescale hf hw hp hρ hl h hr hr' hi
    (secant_pos (u := base b c s) (v := slope a b c s) ht.left ht.right hu).le
    (hs.affine hl hr.1 hi ht.touch)

theorem two_steps (hp : 0 < p) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hl : 0 ≤ l) (h : l ≤ p*ρ*(2-ρ)*Sweep.reach f)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : ρ ≤ 4*r-2*r^2)
    (hs : Supports l r a b c) (hx : x ∈ Icc (0:ℝ) 1)
    (hu : Slice a b c u 0 x) (hv : Slice a b c v x 1) :
    p * mass f w p ρ ≤ ρ * (area a b c u 0 x + area a b c v x 1) := by
  have hm := slice_bound hf hw hp hρ hl h hr hr' hs le_rfl hx.2 hx.1 hu
  have hn := slice_bound hf hw hp hρ hl h hr hr' hs hx.1 le_rfl hx.2 hv
  rw [mul_zero,mass_zero] at hm
  rw [mul_one] at hn
  linarith only [hm,hn]

end ShellBound

end PeriodicFronts
