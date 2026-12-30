module
public import Solutions.TwinVelocityLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Testing the sensor derivative with polynomials across the cuts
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

namespace Coupling
variable {H : Coupling d}

def weightAt (H : Coupling d) (g : ℝ → ℝ) (t : ℝ) := g (sensor H.P.Y t)
def errorTerm (H : Coupling d) (g : ℝ → ℝ) (t : ℝ) :=
  H.ns t * (H.weightAt g t * H.vel₁ t)
def readTest (H : Coupling d) (l r : ℝ) (g : ℝ → ℝ) :=
  ∫ t in Icc l r, H.nD t * H.weightAt g t

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem observed_mem (t : ℝ) : sensor H.P.Y t ∈ Icc (-14) 14 :=
  abs_le.mp ((h₀.frame₁ 0).sensor_bound t)

theorem weight_cont (hg : ContinuousOn g (Icc (-14) 14)) : Continuous (H.weightAt g) :=
  hg.comp_continuous h₀.sensor₁.continuous h₀.observed_mem

theorem error_cont (hg : Continuous g) : Continuous (H.errorTerm g) :=
  h₀.ns_cont.mul ((h₀.weight_cont hg.continuousOn).mul h₀.vel₁_cont)

theorem weight_int (ha : 0 < H.amp) (hg : ContinuousOn g (Icc (-14) 14)) (l r : ℝ) :
    IntegrableOn (fun t => H.nD t * H.weightAt g t) (Icc l r) :=
  (h₀.nD_int ha l r).mul_continuousOn (h₀.weight_cont hg).continuousOn isCompact_Icc

theorem weight_deriv (P : Polynomial ℝ) (ht : H.regular t) :
    HasDerivAt (fun u => H.ns u * H.weightAt (fun x => P.eval x) u)
      (H.nD t * H.weightAt (fun x => P.eval x) t +
        H.errorTerm (fun x => P.derivative.eval x) t) t :=
  (h₀.ns_deriv ht).mul ((P.hasDerivAt _).comp t
    (h₀.sensor₁.differentiable (by norm_num) t).hasDerivAt)

theorem read_parts (ha : 0 < H.amp) (hl : l ≤ r) (P : Polynomial ℝ) :
    H.readTest l r (fun x => P.eval x) +
      (∫ t in Icc l r, H.errorTerm (fun x => P.derivative.eval x) t) =
    H.ns r * H.weightAt (fun x => P.eval x) r - H.ns l * H.weightAt (fun x => P.eval x) l := by
  have hi := h₀.weight_int ha (poly_cont P).continuousOn l r
  have hj : IntegrableOn (H.errorTerm (fun x => P.derivative.eval x)) (Icc l r) :=
    (h₀.error_cont (poly_cont P.derivative)).continuousOn.integrableOn_compact isCompact_Icc
  rw [readTest,← integral_add hi hj]
  exact h₀.fundamental hl
    (h₀.ns_cont.mul (h₀.weight_cont (poly_cont P).continuousOn)).continuousOn
    (fun _ _ ht => h₀.weight_deriv P ht) (hi.add hj)

end Good

end Coupling

end Twin

end PeriodicFronts
