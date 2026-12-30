module
public import Solutions.GaugeResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ordinary derivatives off the finitely many cuts of a clock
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


def drift (A : Sample d) := A.variation.speed A.ε A.H.P.Q A.H.P.z
def reading (A : Sample d) (t : ℝ) := A.drift t + A.speed t*A.H.vel₁ t
def push (A : Sample d) (t x : ℝ) := A.flux t x/B x

theorem regular_rate (ht : H₀.regular t)
    (hs : ∀ u, H₀.regular u → ContDiffAt ℝ ∞ f u)
    (hd : ∀ u, H₀.regular u → HasDerivAt f (g u) u) : ContinuousAt g t := by
  refine (smooth_derivAt (hs _ ht)).continuousAt.congr ?_
  filter_upwards [H₀.regular_open.mem_nhds ht] with u hu
  exact (hd u hu).deriv

namespace Valid
variable (h : A₀.Valid W k K)
include h

theorem speed_cont (ht : A₀.H.regular t) : ContinuousAt A₀.speed t :=
  regular_rate ht (fun _ hu => h.smooth hu) fun u hu =>
    ordinary_of_left (h.deriv_left u) ((h.smooth hu).differentiableAt (by simp))

theorem obs_smooth (ht : A₀.H.regular t) : ContDiffAt ℝ ∞ A₀.obs t :=
  (h.raw.read_smooth h.toReference).contDiffAt.add ((h.smooth ht).mul
    ((h.law A₀.s).read_smooth h.toReference).contDiffAt)

theorem obs_deriv (ht : A₀.H.regular t) : HasDerivAt A₀.obs (A₀.reading t) t := by
  refine ordinary_of_left ?_ ((h.obs_smooth ht).differentiableAt (by simp))
  rw [reading, Twin.Coupling.vel₁,h.velocity]
  exact h.raw.read_left (h.law A₀.s) (h.deriv_left t)
    (h.level t) (h.level_smooth.differentiable (by simp) t)

theorem reading_cont (ht : A₀.H.regular t) : ContinuousAt A₀.reading t :=
  regular_rate ht (fun _ hu => h.obs_smooth hu) fun _ hu => h.obs_deriv hu

theorem mass_smooth (ht : A₀.H.regular t) (hx : x ∈ openLevels) :
    ContDiffAt ℝ ∞ (fun u => A₀.variation.G u x) t := by
  have ha (J : Mode) (hj : J.Regular) : ContDiffAt ℝ ∞ (fun u => J.G u x) t :=
    (hj.mass t hx).comp t (g := Function.uncurry J.G) (f := fun u => (u,x))
      (contDiff_id.prodMk contDiff_const).contDiffAt
  exact (ha _ h.raw.toRegular).add ((h.smooth ht).mul (ha _ (h.law A₀.s).toRegular))

theorem shape_smooth_time (ht : A₀.H.regular t) (hx : x ∈ openLevels) :
    ContDiffAt ℝ ∞ (fun u => A₀.shape u x) t :=
  (h.mass_smooth ht hx).sub ((h.mass_smooth ht (levels_open zero_level)).mul contDiffAt_const)

end Valid

end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
