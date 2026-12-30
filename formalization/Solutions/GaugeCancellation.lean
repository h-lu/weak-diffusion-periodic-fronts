module
public import Solutions.GaugeDriftLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Subtracting the sensor test removes the unobserved clock velocity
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

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}


variable {I : Set ℝ} {m : ℝ → ℝ}

theorem cancel_forcing (hm : SelectedBranch m I) (hf : F.Valid d) (hv : s ∈ band)
    (f : ℝ → ℝ) (x : ℝ) :
    2*(-(F.P s x ^ 2)*(B x*(-traceValue F (prior f) s))) -
      (F.P s x)^2*(2*B x*density f x) - clampBand (turnForcing F f x) s -
      geomDiff F (prior f) s * PeriodicFronts.F (m s) * clampBand (clockTest F m x) s = 0 := by
  have he := cancel_rate hm hf hv (prior f) x
  rw [clampBand_eq _ hv] at he ⊢
  unfold turnForcing
  linarith only [he]

namespace Sample
variable {A₀ : Sample d} {p : ℝ → ℝ}

def branchError (A : Sample d) (p g : ℝ → ℝ) (x t : ℝ) :=
  A.push t x - A.H.weightAt (clampBand g) t - A.reading t * A.H.weightAt (clampBand p) t

theorem Valid.split_error (h : A₀.Valid W k K) (p g : ℝ → ℝ) (hx : x ∈ levels) (t : ℝ) :
    A₀.branchError p g x t =
      2*(-(A₀.ratioAt t x^2)*(B x*A₀.offset t)) -
        (A₀.ratioAt t x)^2*(2*B x*density (A₀.shape t) x) -
        A₀.H.weightAt (clampBand g) t - A₀.drift t * A₀.H.weightAt (clampBand p) t +
        A₀.speed t * (2*A₀.ratioAt t x - A₀.H.weightAt (clampBand p) t*A₀.H.vel₁ t) := by
  unfold branchError push reading ratioAt density
  rw [h.expand t (levels_open hx)]
  have hb := B_pos (levels_open hx)
  field_simp
  ring

end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
