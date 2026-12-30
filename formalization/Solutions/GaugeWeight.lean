module
public import Solutions.GaugePast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform weighted tests for the centered variation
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

namespace Sample
variable {A₀ : Sample d}


open Barrier

def tailC (k K L : ℝ) := supply k*sourceC k L/damping K
def scaledC (k K L : ℝ) := sourceC k L/tailC k K L

theorem tailC_pos (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) : 0 < tailC k K L :=
  div_pos (mul_pos (supply_pos hk) (sourceC_pos hk hL)) (damping_pos hK)

theorem scaledC_pos (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) : 0 < scaledC k K L :=
  div_pos (sourceC_pos hk hL) (tailC_pos hk hK hL)

namespace Estimated
variable (h : A₀.Estimated W k K L M)
include h

theorem tail (ht : t ≤ A₀.cutoff) (hx : x ∈ openLevels) :
    |A₀.shape t x| ≤ tailC k K L*M*cap weight x := by
  have hh := Barrier.past (Q := A₀.H.P.Q) h.visc h.pos h.big (mul_nonneg (sourceC_pos h.pos h.grad_pos).le
    h.error_nn) h.shape_cont (fun _ hu _ hy => h.coarse (hu.trans ht) hy)
      (fun u _ hy => h.pressure_range u hy) (fun _ hu => h.motion (hu.trans ht)) hx
  exact hh.trans_eq (by unfold tailC; ring)

theorem tested (hm : 0 < M) (ht : t ≤ A₀.cutoff) :
    Zoom.Tested weight A₀.ε (scaledC k K L) A₀.H.P.Q
      (fun u x => (tailC k K L*M)⁻¹*A₀.shape u x) A₀.clock t := by
  have hp := tailC_pos h.pos h.big h.grad_pos
  have hu := mul_pos hp hm
  refine ⟨fun x hx => ?_,⟨_,h.deriv_left t⟩,?_⟩
  · rw [abs_mul,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu]
    exact h.tail ht hx
  have hh := scale_motion (h.motion ht) (inv_pos.mpr hu)
  rwa [show (tailC k K L*M)⁻¹*(sourceC k L*M) = scaledC k K L by
    unfold scaledC
    field_simp] at hh

end Estimated


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
