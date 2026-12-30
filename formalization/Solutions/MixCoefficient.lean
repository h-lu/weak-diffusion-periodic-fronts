module
public import Solutions.MixSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise bounds for the diffusion coefficient and its flux
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

structure Coeff (k K : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : Smooth f
  lower : ∀ x ∈ openLevels, k ≤ f x
  upper : ∀ x ∈ openLevels, f x ≤ K
  bounds : ∀ x ∈ openLevels, |dx f x| + |dxx f x| ≤ K

theorem Flow.coeff (F : Flow α k K l r) (ht : t ∈ F.regular) :
    Coeff k K (F.a t) := by
  have ha := F.space (H := F.a) (by simp) ht
  have he (x : ℝ) (hx : x ∈ openLevels) :
      k ≤ F.a t x ∧ F.a t x ≤ K ∧ |dx (F.a t) x| + |dxx (F.a t) x| ≤ K := by
    have hh := (F.data _ (F.incl ht)).2.2.2.2.2.2.2 (artanh x)
    dsimp only at hh
    rwa [dx_tanh ha,dxx_tanh ha,tanh_artanh hx] at hh
  exact ⟨ha,fun x hx => (he x hx).1,fun x hx => (he x hx).2.1,fun x hx => (he x hx).2.2⟩

theorem dx_B (x : ℝ) : dx B x = -2*x*B x := by
  rw [dx,(B_deriv x).deriv,mul_comm]

theorem dxx_B (hx : x ∈ openLevels) : dxx B x = (4*x^2-2*B x)*B x := by
  have hh := (dx_congr (f := dx B) (g := fun y => -2*y*B y) (fun y _ => dx_B y) hx)
  rw [dx_mul (f := fun y => -2*y) (contDiffOn_const.mul contDiffOn_id) B_smooth hx,
    dx_B,dx_scale (g := fun y => y) contDiffOn_id hx,dx_id] at hh
  rw [dxx,hh]
  ring

theorem product_first (hf : Smooth f) (hx : x ∈ openLevels) :
    deriv (fun y => B y * f y) x = dx f x - 2*x*f x := by
  rw [((B_deriv x).fun_mul (diff hf hx)).deriv,dx]
  ring

theorem product_second (hf : Smooth f) (hx : x ∈ openLevels) :
    B x * deriv (deriv (fun y => B y * f y)) x =
      dxx f x - 2*x*dx f x - 2*B x*f x := by
  change dx (deriv (fun y => B y * f y)) x = _
  rw [dx_congr (g := fun y => dx f y-2*y*f y) (fun _ hy => product_first hf hy) hx,
    dx_sub (dx_smooth hf) (g := fun y => 2*y*f y)
      ((contDiffOn_const.mul contDiffOn_id).mul hf) hx,
    dx_mul (f := fun y => 2*y) (contDiffOn_const.mul contDiffOn_id) hf hx,
    dx_scale (g := fun y => y) contDiffOn_id hx,dx_id]
  unfold dxx
  ring

theorem diffusion_second (hf : Smooth f) (hx : x ∈ openLevels) :
    deriv (deriv (fun y => B y^2*f y)) x =
      dxx f x - 6*x*dx f x + (8*x^2-4*B x)*f x := by
  have he := product_second (f := fun y => B y*f y) (B_smooth.mul hf) hx
  rw [dxx_mul B_smooth hf hx,dx_mul B_smooth hf hx,dx_B,dxx_B hx] at he
  rw [show (fun y => B y^2*f y) = (fun y => B y*(B y*f y)) by
    funext y; rw [sq,mul_assoc]]
  apply mul_left_cancel₀ (B_pos hx).ne'
  linarith only [he]

end Mix

end PeriodicFronts
