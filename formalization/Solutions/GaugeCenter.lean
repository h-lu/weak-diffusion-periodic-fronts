module
public import Solutions.GaugeDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Centering the primitive and recovering its ordinary derivatives
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


def strip (g : ℝ → ℝ) (x : ℝ) := g x-g 0*B x

theorem strip_zero (g : ℝ → ℝ) : strip g 0 = 0 := by simp [strip,B]

theorem strip_smooth (hg : Mix.Smooth g) : Mix.Smooth (strip g) :=
  hg.sub (contDiffOn_const.mul Mix.B_smooth)

theorem strip_first (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    deriv (strip g) x = deriv g x + 2*x*g 0 := by
  unfold strip
  rw [((Mix.diff hg hx).fun_sub ((B_deriv x).const_mul (g 0))).deriv]
  ring

theorem strip_second (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    deriv (deriv (strip g)) x = deriv (deriv g) x + 2*g 0 := by
  have hd := (Mix.twice hg hx).fun_add (((hasDerivAt_id' x).const_mul 2).mul_const (g 0))
  apply HasDerivAt.deriv
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using strip_first hg hy

structure Local (g : ℝ → ℝ) (x M : ℝ) : Prop where
  value : |g x| ≤ M
  first : |deriv g x| ≤ M
  second : |deriv (deriv g) x| ≤ M

theorem strip_origin (hk : 0 < k) (hb : k ≤ B x) (hs : |strip g x| ≤ M) :
    |g 0| ≤ (|g x|+M)/k := by
  rw [le_div_iff₀ hk]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  rw [← abs_of_pos (hk.trans_le hb),← abs_mul]
  rw [show g 0*B x = g x-strip g x by unfold strip; ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl hs)

theorem strip_recover (hg : Mix.Smooth g) (hx : x ∈ openLevels)
    (hs : Local (strip g) x M) (hu : |g 0| ≤ L) :
    |deriv g x| ≤ M+2*L ∧ |deriv (deriv g) x| ≤ M+2*L := by
  have he : |2*x*g 0| ≤ 2*L := by
    rw [mul_assoc,abs_mul,abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (Mix.abs_unit_mul (Mix.abs_level hx) hu) two_pos.le
  have hf := (abs_sub (deriv (strip g) x) (2*x*g 0)).trans (add_le_add hs.first he)
  have hv := (abs_sub (deriv (deriv (strip g)) x) (2*g 0)).trans
    (add_le_add hs.second (show |2*g 0| ≤ 2*L by rw [abs_mul,abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hu two_pos.le))
  rw [strip_first hg hx,add_sub_cancel_right] at hf
  rw [strip_second hg hx,add_sub_cancel_right] at hv
  exact ⟨hf,hv⟩


end Gauge

end PastFlow

end Attract

end PeriodicFronts
