module
public import Solutions.MixStretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Second spatial derivatives, local maxima and the even boundary test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem dxx_add (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    dxx (fun y => f y + g y) x = dxx f x + dxx g x :=
  (dx_congr (g := fun y => dx f y + dx g y) (fun _ hy => dx_add hf hg hy) hx).trans
    (dx_add (dx_smooth hf) (dx_smooth hg) hx)

theorem dxx_sub (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    dxx (fun y => f y - g y) x = dxx f x - dxx g x :=
  (dx_congr (g := fun y => dx f y - dx g y) (fun _ hy => dx_sub hf hg hy) hx).trans
    (dx_sub (dx_smooth hf) (dx_smooth hg) hx)

theorem dxx_scale (hg : Smooth g) (hx : x ∈ openLevels) (c : ℝ) :
    dxx (fun y => c*g y) x = c*dxx g x :=
  (dx_congr (g := fun y => c*dx g y) (fun _ hy => dx_scale hg hy c) hx).trans
    (dx_scale (dx_smooth hg) hx c)

theorem dxx_mul (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    dxx (fun y => f y*g y) x =
      dxx f x*g x + 2*dx f x*dx g x + f x*dxx g x := by
  refine (dx_congr (g := fun y => dx f y * g y + f y * dx g y)
    (fun _ hy => dx_mul hf hg hy) hx).trans ?_
  rw [dx_add (f := fun y => dx f y*g y) (g := fun y => f y*dx g y)
    ((dx_smooth hf).mul hg) (hf.mul (dx_smooth hg)) hx,dx_mul (dx_smooth hf) hg hx,
      dx_mul hf (dx_smooth hg) hx]
  unfold dxx
  ring

theorem dxx_sq (hf : Smooth f) (hx : x ∈ openLevels) :
    dxx (fun y => f y^2) x = 2*f x*dxx f x + 2*(dx f x)^2 := by
  simp_rw [sq]
  rw [dxx_mul hf hf hx]
  ring

theorem maximum (hf : Smooth f) (hx : x ∈ openLevels) (hm : IsLocalMax f x) :
    dx f x = 0 ∧ dxx f x ≤ 0 := by
  obtain ⟨hd,he⟩ := spatial_max_sign hm (g := deriv f)
    ((isOpen_Ioo.eventually_mem hx).mono fun _ hy => diff hf hy) (twice hf hx)
  have hz : dx f x = 0 := by rw [dx,hd,mul_zero]
  rw [dxx_eq hf hx,hz,mul_zero,sub_zero]
  exact ⟨rfl,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he⟩

theorem even_max (hf : ∀ y ∈ openLevels, f |y| = f y) (hx : x ∈ levels)
    (hm : ∀ y ∈ levels, f y ≤ f x) : IsLocalMax f x := by
  filter_upwards [isOpen_Ioo.mem_nhds (levels_open hx)] with y hy
  exact (hf y hy).symm.le.trans (hm _ ⟨abs_nonneg _,abs_lt.mpr hy⟩)

end Mix

end PeriodicFronts
