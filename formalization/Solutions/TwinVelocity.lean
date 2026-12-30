module
public import Solutions.TwinFieldLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiation of the normalized sensor difference across matched physical times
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

def vel₁ (H : Coupling d) := deriv (sensor H.P.Y)
def vel₂ (H : Coupling d) (t : ℝ) := deriv (sensor H.Q.Y) (H.f t)
def gapP (H : Coupling d) (t : ℝ) :=
  (inverseSlope H.Q.Q (H.f t) (H.Q.z (H.f t))-inverseSlope H.P.Q t (H.P.z t))/H.amp
def nV (H : Coupling d) (t : ℝ) := (H.vel₂ t-H.vel₁ t)/H.amp
def nD (H : Coupling d) (t : ℝ) := H.nV t+H.nl t*H.vel₂ t

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem sensor₁ : ContDiff ℝ ∞ (sensor H.P.Y) :=
  sensor_smooth (h₀.frame₁ 0) (h₀.fst.alt.2.1.1.electric_smooth h₀.visc h₀.relax) h₀.relax

theorem sensor₂ : ContDiff ℝ ∞ (sensor H.Q.Y) :=
  sensor_smooth (h₀.frame₂ 0) (h₀.snd.alt.2.1.1.electric_smooth h₀.visc h₀.relax) h₀.relax

theorem vel₁_cont : Continuous H.vel₁ :=
  (contDiff_infty_iff_deriv.mp h₀.sensor₁).2.continuous

theorem vel₂_cont : Continuous H.vel₂ :=
  (contDiff_infty_iff_deriv.mp h₀.sensor₂).2.continuous.comp h₀.continuous

theorem vel₁_bound (t : ℝ) : |H.vel₁ t| ≤ 20 := by
  have hv := (h₀.pair 0).fst.boundedV t
  rw [left,(h₀.frame₁ 0).dz_eq,abs_mul,(h₀.orient 0).abs_eq,one_mul] at hv
  exact hv

theorem vel₂_bound (t : ℝ) : |H.vel₂ t| ≤ 20 := by
  have hv := (h₀.pair 0).snd.boundedV (H.f t)
  rw [right,(h₀.frame₂ 0).dz_eq,abs_mul,(h₀.orient 0).abs_eq,one_mul] at hv
  exact hv

theorem ns_cont : Continuous H.ns :=
  ((h₀.sensor₂.continuous.comp h₀.continuous).sub h₀.sensor₁.continuous).div_const _

theorem nD_cont (ht : H.regular t) : ContinuousAt H.nD t :=
  (((h₀.vel₂_cont.sub h₀.vel₁_cont).div_const _).continuousAt).add
    (((h₀.lam_smooth ht).continuousAt.div_const _).mul h₀.vel₂_cont.continuousAt)

theorem ns_deriv (ht : H.regular t) : HasDerivAt H.ns (H.nD t) t := by
  have hv := (h₀.sensor₂.differentiable (by norm_num) (H.f t)).hasDerivAt.comp t
    (h₀.rate_pos ht).1.hasDerivAt
  have hu := (h₀.sensor₁.differentiable (by norm_num) t).hasDerivAt
  refine ((hv.fun_sub hu).div_const _).congr_deriv ?_
  rw [nD,nV,nl,lam_eq ht,rate,vel₁,vel₂]
  ring

end Good

end Coupling

end Twin

end PeriodicFronts
