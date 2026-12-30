module
public import Solutions.GaugeEstimated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The centered evolution and its exact pressure flux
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


def pressure (A : Sample d) := inverseSlope A.H.P.Q
def offset (A : Sample d) (t : ℝ) := A.variation.G t 0

def flux (A : Sample d) (t x : ℝ) :=
  A.pressure t x ^ 2 * deriv (deriv (A.variation.G t)) x + 2*A.speed t*A.pressure t x

namespace Valid
variable (h : A₀.Valid W k K)
include h

theorem expand (t : ℝ) (hx : x ∈ openLevels) :
    A₀.flux t x = A₀.pressure t x^2*deriv (deriv (A₀.shape t)) x +
      (-2*A₀.offset t)*A₀.pressure t x^2 + (2*A₀.speed t)*A₀.pressure t x := by
  have hg : Mix.Smooth (A₀.variation.G t) := h.regular_space t
  rw [flux,shape,strip_second hg hx,offset]
  ring

theorem mass_rate (t : ℝ) (hx : x ∈ openLevels) :
    HasDerivWithinAt (fun u => A₀.variation.G u x)
      (A₀.ε*A₀.flux t x +
        (7*A₀.variation.e t + A₀.speed t*F (electric A₀.H.P.Y t))*B x) (Iic t) t := by
  refine (h.raw.mass_left (h.law A₀.s) (h.deriv_left t) hx).congr_deriv ?_
  simp only [flux,pressure,variation,matched,speed,neutral,tangent]
  ring

theorem shape_rate (t : ℝ) (hx : x ∈ openLevels) :
    HasDerivWithinAt (fun u => A₀.shape u x)
      (A₀.ε*(A₀.flux t x - A₀.flux t 0 * B x)) (Iic t) t := by
  refine ((h.mass_rate t hx).fun_sub
    ((h.mass_rate t (levels_open zero_level)).mul_const (B x))).congr_deriv ?_
  rw [show B 0 = 1 by norm_num [B]]
  ring

theorem shape_cont (S : Set ℝ) :
    ContinuousOn (Function.uncurry A₀.shape) (S ×ˢ openLevels) := by
  have hc := h.primitive_cont S
  have hb : Continuous B := continuous_const.sub (continuous_id'.pow 2)
  have hm : MapsTo (fun z : ℝ × ℝ => (z.1,(0:ℝ))) (S ×ˢ openLevels) (S ×ˢ openLevels) :=
    fun _ hz => ⟨hz.1,levels_open zero_level⟩
  have hu := hc.comp (continuous_fst.prodMk continuous_const).continuousOn hm
  exact hc.sub (hu.mul (hb.comp (show Continuous (@Prod.snd ℝ ℝ) from continuous_snd)).continuousOn)

theorem shape_even (ht : t ≤ A₀.cutoff) (hx : x ∈ openLevels) :
    A₀.shape t (-x) = A₀.shape t x := by
  have hu := ht.trans h.past
  simp only [shape,strip,variation,matched,Mode.change,h.raw.even hu hx,(h.law A₀.s).even hu hx,
    B,neg_sq]

theorem coarse (ht : t ≤ A₀.cutoff) (hx : x ∈ openLevels) :
    |A₀.shape t x| ≤ 2*√(B x) := by
  have hu := (h.unit t ht).mass 0 (levels_open zero_level)
  rw [show B 0 = 1 by norm_num [B],sqrt_one,mul_one] at hu
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (B_pos hx),two_mul]
  exact add_le_add (by simpa only [one_mul] using (h.unit t ht).mass x hx)
    ((mul_le_of_le_one_left (B_pos hx).le hu).trans (B_sqrt hx))

end Valid


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
