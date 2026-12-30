module
public import Solutions.MixEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Calculus in the coordinate whose derivative is B times the level derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

abbrev Smooth (g : ℝ → ℝ) := ContDiffOn ℝ ∞ g openLevels

def dx (g : ℝ → ℝ) (x : ℝ) := B x * deriv g x

def dxx (g : ℝ → ℝ) := dx (dx g)

theorem dx_smooth (hg : Smooth g) : Smooth (dx g) := B_smooth.mul (diff_smooth hg)

theorem dx_congr (he : EqOn f g openLevels) (hx : x ∈ openLevels) :
    dx f x = dx g x := by rw [dx,dx,he.deriv isOpen_Ioo hx]

theorem dx_id (x : ℝ) : dx (fun u => u) x = B x := by simp [dx]

theorem dx_const (c x : ℝ) : dx (fun _ => c) x = 0 := by simp [dx]

theorem dx_add (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    dx (fun y => f y + g y) x = dx f x + dx g x := by
  rw [dx,((diff hf hx).fun_add (diff hg hx)).deriv,dx,dx,mul_add]

theorem dx_sub (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    dx (fun y => f y - g y) x = dx f x - dx g x := by
  rw [dx,((diff hf hx).fun_sub (diff hg hx)).deriv,dx,dx,mul_sub]

theorem dx_mul (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    dx (fun y => f y * g y) x = dx f x * g x + f x * dx g x := by
  rw [dx,((diff hf hx).fun_mul (diff hg hx)).deriv,dx,dx]
  ring

theorem dx_scale (hg : Smooth g) (hx : x ∈ openLevels) (c : ℝ) :
    dx (fun y => c * g y) x = c * dx g x := by
  rw [dx,((diff hg hx).const_mul c).deriv,dx]
  ring

theorem dxx_eq (hg : Smooth g) (hx : x ∈ openLevels) :
    dxx g x = B x^2 * deriv (deriv g) x - 2*x*dx g x := by
  unfold dxx dx
  rw [((B_deriv x).fun_mul (twice hg hx)).deriv]
  ring

theorem dx_tanh (hg : Smooth g) (z : ℝ) :
    deriv (fun u => g (tanh u)) z = dx g (tanh z) := by
  have hh := ((diff hg (stretch_mem z)).comp z (stretch_deriv z)).deriv
  exact hh.trans (mul_comm _ _)

theorem dxx_tanh (hg : Smooth g) (z : ℝ) :
    deriv (deriv (fun u => g (tanh u))) z = dxx g (tanh z) := by
  rw [show deriv (fun u => g (tanh u)) = fun u => dx g (tanh u) from
    funext (dx_tanh hg),dx_tanh (dx_smooth hg)]
  rfl

end Mix

end PeriodicFronts
