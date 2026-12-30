module
public import Solutions.ModePastJets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiation at the moving observation level including the case d = 0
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


def Mode.read (P : Mode) (Z : ℝ → ℝ) (t : ℝ) := P.G t (Z t)

theorem Reference.level_smooth (h : Reference D₀ W k K ε η) : ContDiff ℝ ∞ D₀.P.z := by
  obtain ⟨n,hn,_,hz⟩ := h.profile
  rw [hz]
  exact (contDiff_const.mul (hn.smooth.comp (contDiff_id.prodMk contDiff_const))).sub contDiff_const

theorem Reference.level_rate (h : Reference D₀ W k K ε η) (t : ℝ) :
    deriv D₀.P.z t =
      -inverseSlope D₀.P.Q t (D₀.P.z t) *
        (D₀.P.z t * F (electric D₀.P.Y t) -
          ε*deriv (inverseSlope D₀.P.Q t) (D₀.P.z t)) := by
  have hz := h.level t
  have hv := (h.level_smooth.differentiable (by simp) t).hasDerivAt
  obtain ⟨n,hn,hq,he⟩ := h.profile
  have hc : (fun u => quantile d n u (D₀.P.z u)) = (fun _ => |d|) := by
    ext u
    rw [he,crossLevel,hn.quantile_level]
  have hd := plane_derivative (f := Function.uncurry (quantile d n))
    ((hn.quantile_smoothAt t hz).differentiableAt (by simp))
    (hn.position_time t hz) ((hn.quantile_space t hz).differentiableAt (by simp)).hasDerivAt
  have hu := hd.comp_hasDerivAt (f := fun u => (u,D₀.P.z u)) t (HasDerivAt.prodMk (hasDerivAt_id' t) hv)
  have hh := hu.deriv
  rw [show Function.uncurry (quantile d n) ∘ (fun u => (u,D₀.P.z u)) =
      (fun _ => |d|) from hc,deriv_const,twoPartials_apply,mul_one] at hh
  rw [hq,inverseSlope]
  have hp := hn.slope_pos t hz
  field_simp
  unfold Plan.slope
  linarith only [hh]

theorem Mode.Regular.read_smooth (hp : P.Regular) (h : Reference D₀ W k K ε η) :
    ContDiff ℝ ∞ (P.read D₀.P.z) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  exact (hp.mass t (h.level t)).comp t (g := Function.uncurry P.G)
    (f := fun u => (u,D₀.P.z u)) (contDiff_id.prodMk h.level_smooth).contDiffAt

def Mode.speed (P : Mode) (ε : ℝ) (Q : Positions) (Z : ℝ → ℝ) (t : ℝ) :=
  ε*inverseSlope Q t (Z t)^2*deriv (deriv (P.G t)) (Z t) +
    7*P.e t*B (Z t) + deriv (P.G t) (Z t)*deriv Z t

theorem Mode.Equation.read_rate (hp : P.Equation ε η s E Q Z)
    (hz : Z t ∈ openLevels) (hd : DifferentiableAt ℝ Z t) :
    HasDerivAt (P.read Z) (P.speed ε Q Z t) t := by
  have hh := plane_derivative (f := Function.uncurry P.G)
    ((hp.mass t hz).differentiableAt (by simp)) (hp.primitive t hz) (Mix.diff (hp.space t) hz)
  refine (hh.comp_hasDerivAt (f := fun u => (u,Z u)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) hd.hasDerivAt)).congr_deriv ?_
  rw [twoPartials_apply,mul_one]
  rfl

theorem Reference.velocity (h : Reference D₀ W k K ε η) (t : ℝ) :
    deriv (sensor D₀.P.Y) t = (neutral D₀ ε).read D₀.P.z t :=
  ((h.frame₁ 0).sensor_deriv t).deriv


end PastFlow

end Attract

end PeriodicFronts
