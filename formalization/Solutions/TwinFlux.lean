module
public import Solutions.TwinTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Centered forcing from even fluxes with controlled endpoint behavior
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

def restore (g : ℝ → ℝ) (x : ℝ) := deriv (deriv g) x + 2*g 0
def EvenOn (g : ℝ → ℝ) := ∀ x ∈ openLevels, g (-x) = g x

theorem restore_congr (he : EqOn f g openLevels) (hx : x ∈ openLevels) :
    restore f x = restore g x := by
  have hh := he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
  rw [restore,restore,hh.deriv.deriv_eq,he (levels_open zero_level)]

theorem restore_add (hf : Mix.Smooth f) (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    restore (fun y => f y+g y) x = restore f x+restore g x := by
  have hh : deriv (fun y => f y+g y) =ᶠ[𝓝 x] fun y => deriv f y+deriv g y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((Mix.diff hf hy).fun_add (Mix.diff hg hy)).deriv
  rw [restore,hh.deriv_eq,((Mix.twice hf hx).fun_add (Mix.twice hg hx)).deriv,restore,restore]
  ring

theorem restore_sub (hf : Mix.Smooth f) (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    restore (fun y => f y-g y) x = restore f x-restore g x := by
  have hh : deriv (fun y => f y-g y) =ᶠ[𝓝 x] fun y => deriv f y-deriv g y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((Mix.diff hf hy).fun_sub (Mix.diff hg hy)).deriv
  rw [restore,hh.deriv_eq,((Mix.twice hf hx).fun_sub (Mix.twice hg hx)).deriv,restore,restore]
  ring

theorem restore_scale (hg : Mix.Smooth g) (hx : x ∈ openLevels) (c : ℝ) :
    restore (fun y => c*g y) x = c*restore g x := by
  rw [restore,deriv_const_mul_field',deriv_const_mul_field,restore]
  ring

theorem reflect (hx : x ∈ openLevels) : -x ∈ openLevels := by
  constructor <;> linarith only [hx.1,hx.2]

theorem EvenOn.odd (he : EvenOn g) (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    deriv g (-x) = -deriv g x := by
  have hh : HasDerivAt g (deriv g (-x)*(-1)) x := by
    refine ((Mix.diff hg (reflect hx)).comp x (hasDerivAt_id' x).fun_neg).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (he _ hy).symm
  linarith only [hh.unique (Mix.diff hg hx)]

theorem EvenOn.restore_even (he : EvenOn g) (hg : Mix.Smooth g) : EvenOn (restore g) := by
  intro x hx
  have hh : HasDerivAt (fun y => -deriv g y) (deriv (deriv g) (-x)*(-1)) x := by
    refine ((Mix.twice hg (reflect hx)).comp x (hasDerivAt_id' x).fun_neg).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (he.odd hg hy).symm
  unfold restore
  linarith only [hh.unique (Mix.twice hg hx).fun_neg]

structure Flux (L : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : Mix.Smooth g
  even : EvenOn g
  value : ∀ x ∈ levels, |g x| ≤ L*B x
  first : ∀ x ∈ levels, |deriv g x| ≤ L
  second : ∀ x ∈ levels, |B x*deriv (deriv g) x| ≤ L

end Twin

end PeriodicFronts
