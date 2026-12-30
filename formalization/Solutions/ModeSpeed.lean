module
public import Solutions.ModeDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A strictly positive speed bound on the entire periodic range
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


theorem deriv_cycle (hf : Function.Periodic f T) (hd : Differentiable ℝ f) :
    Function.Periodic (deriv f) T := by
  intro t
  have he := (hd (t+T)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const T)
  rw [mul_one,show f ∘ (fun x => x+T) = f from funext hf] at he
  exact he.deriv.symm

def Mode.SpeedBand (J : Mode) (Z : ℝ → ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∀ t, |J.e t| + |J.G t (Z t)| ∈ Icc m M

theorem speed_band (h : D₀.Good W W k K ε η) (hp : FirstReturn W ε η D₀.P.Y T) :
    (tangent ε (electric D₀.P.Y) D₀.P.Q).SpeedBand D₀.P.z := by
  have he := hp.1.1.1.electric_smooth h.visc h.relax
  have hv : ContDiff ℝ ∞ (sensor D₀.P.Y) :=
    Twin.Coupling.sensor_smooth (h.frame₁ 0) he h.relax
  have hh := hp.2.2.1.2.1
  have hc := deriv_cycle (show Function.Periodic (electric D₀.P.Y) T from
    hh.comp (fun p => field (base p))) (he.differentiable (by simp))
  have hs := deriv_cycle (show Function.Periodic (sensor D₀.P.Y) T from
    hh.comp (fun p => observe (base p))) (hv.differentiable (by simp))
  let g := fun t => |deriv (electric D₀.P.Y) t| + |deriv (sensor D₀.P.Y) t|
  have hg : Function.Periodic g T := by intro t; unfold g; rw [hc t,hs t]
  have hu : Continuous g := (contDiff_infty_iff_deriv.mp he).2.continuous.abs.add
    (contDiff_infty_iff_deriv.mp hv).2.continuous.abs
  have hK := hg.compact_of_continuous hp.2.2.1.1.ne' hu
  obtain ⟨_,⟨u,rfl⟩,hl⟩ := hK.exists_isMinOn (range_nonempty g) continuousOn_id
  obtain ⟨_,⟨v,rfl⟩,hr⟩ := hK.exists_isMaxOn (range_nonempty g) continuousOn_id
  refine ⟨g u,g v,joint_speed_pos h u,fun t => ?_⟩
  have hv' : deriv (sensor D₀.P.Y) t = (tangent ε (electric D₀.P.Y) D₀.P.Q).G t (D₀.P.z t) :=
    ((h.frame₁ 0).sensor_deriv t).deriv
  rw [← hv']
  exact ⟨hl (mem_range_self t),hr (mem_range_self t)⟩


end PastFlow

end Attract

end PeriodicFronts
