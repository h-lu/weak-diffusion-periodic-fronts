module
public import Solutions.GaugeReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Testing the derivative of the variation by polynomials in the sensor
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

def errorTerm (A : Sample d) (g : ℝ → ℝ) (t : ℝ) :=
  A.obs t * (A.H.weightAt g t * A.H.vel₁ t)
def readTest (A : Sample d) (l r : ℝ) (g : ℝ → ℝ) :=
  ∫ t in Icc l r, A.reading t * A.H.weightAt g t

namespace Estimated
variable (h₀ : A₀.Estimated W k K L M)
include h₀

theorem error_cont (hg : Continuous g) : Continuous (A₀.errorTerm g) :=
  h₀.read_cont.mul ((h₀.weight_cont hg.continuousOn).mul h₀.vel₁_cont)

theorem weight_int (hg : ContinuousOn g (Icc (-14) 14)) (l : ℝ) (hr : r ≤ A₀.cutoff) :
    IntegrableOn (fun t => A₀.reading t * A₀.H.weightAt g t) (Icc l r) :=
  (h₀.reading_int l hr).mul_continuousOn (h₀.weight_cont hg).continuousOn isCompact_Icc

theorem weight_deriv (P : Polynomial ℝ) (ht : A₀.H.regular t) :
    HasDerivAt (fun u => A₀.obs u * A₀.H.weightAt (fun x => P.eval x) u)
      (A₀.reading t * A₀.H.weightAt (fun x => P.eval x) t +
        A₀.errorTerm (fun x => P.derivative.eval x) t) t :=
  (h₀.obs_deriv ht).mul ((P.hasDerivAt _).comp t
    (h₀.sensor₁.differentiable (by norm_num) t).hasDerivAt)

theorem read_parts (hl : l ≤ r) (hr : r ≤ A₀.cutoff) (P : Polynomial ℝ) :
    A₀.readTest l r (fun x => P.eval x) +
      (∫ t in Icc l r, A₀.errorTerm (fun x => P.derivative.eval x) t) =
    A₀.obs r * A₀.H.weightAt (fun x => P.eval x) r - A₀.obs l * A₀.H.weightAt (fun x => P.eval x) l := by
  have hi := h₀.weight_int (poly_cont P).continuousOn l hr
  have hj : IntegrableOn (A₀.errorTerm (fun x => P.derivative.eval x)) (Icc l r) :=
    (h₀.error_cont (poly_cont P.derivative)).continuousOn.integrableOn_compact isCompact_Icc
  rw [readTest,← integral_add hi hj]
  exact h₀.fundamental hl
    (h₀.read_cont.mul (h₀.weight_cont (poly_cont P).continuousOn)).continuousOn
    (fun _ _ ht => h₀.weight_deriv P ht) (hi.add hj)

theorem read_error (hr : r ≤ A₀.cutoff)
    (hl : l ≤ r) (hu : r-l ≤ C) (hg : ContinuousOn g (Icc (-14) 14))
    (P : Polynomial ℝ) (hd : 0 < δ) (hp : ∀ x ∈ Icc (-14) 14, |P.eval x-g x| < δ) :
    |A₀.readTest l r g-A₀.readTest l r (fun x => P.eval x)| ≤ δ*(readingC k L M*C) := by
  have hn : 0 ≤ readingC k L M := (abs_nonneg _).trans (h₀.reading_bound hr)
  rw [readTest,readTest,← integral_sub (h₀.weight_int hg l hr)
    (h₀.weight_int (poly_cont P).continuousOn l hr),← mul_assoc]
  refine le_trans (Twin.Coupling.segment_bound hl ?_)
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hd.le hn))
  intro t ht
  rw [← mul_sub,abs_mul,mul_comm,abs_sub_comm]
  exact mul_le_mul (hp _ (h₀.observed_mem t)).le (h₀.reading_bound (ht.2.trans hr)) (abs_nonneg _) hd.le

end Estimated

end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
