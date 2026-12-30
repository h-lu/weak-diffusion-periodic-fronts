module
public import Solutions.PastTight
public import Solutions.MovingEnvelope
public import Solutions.StretchedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating translations with a varying base point and a possibly zero shift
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

theorem moving_quotient {α : Type*} {l₀ : Filter α} {A S Z : α → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    (ha : ∀ i, 0 < A i) (hA : Tendsto A l₀ (𝓝 0))
    (hs : Tendsto S l₀ (𝓝 s)) (hz : Tendsto Z l₀ (𝓝 z)) :
    Tendsto (fun i => (f (S i + A i * Z i) - f (S i))/A i) l₀ (𝓝 (z*g s)) := by
  choose u hu he using fun i => Moving.secant (a := S i) (b := S i + A i * Z i)
    (fun t _ => hd t)
  have hh := hs.add (hA.mul hz)
  rw [zero_mul,add_zero] at hh
  have hm : Tendsto u l₀ (𝓝 s) := by
    have hl := hs.min hh
    have hr := hs.max hh
    rw [min_self] at hl
    rw [max_self] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun i => (hu i).1) (fun i => (hu i).2)
  refine (hz.mul ((hc.tendsto _).comp hm)).congr (fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [he,add_sub_cancel_left,mul_assoc,mul_div_cancel_left₀ _ (ha i).ne']

def tangentG (ε : ℝ) (E : ℝ → ℝ) (n : ST) (t x : ℝ) :=
  4*(F (E t)*(n t x*(1-n t x))+ε*deriv (n t) x)

theorem tangent_cont (hf : Continuous f) (hn : ContDiff ℝ ∞ (Function.uncurry n)) (ε : ℝ) :
    Continuous (Function.uncurry (tangentG ε f n)) := by
  have h₁ := (SpaceJet.smooth_partial hn).continuous
  have h₂ := hn.continuous
  change Continuous (fun z : ℝ × ℝ => SpaceJet.dx 1 n z.1 z.2) at h₁
  simp only [SpaceJet.dx_one] at h₁
  exact continuous_const.mul (((continuous_const.mul (hf.comp continuous_fst)).mul
    (h₂.mul (continuous_const.sub h₂))).add (continuous_const.mul h₁))

theorem tangent_deriv (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : ClassicalDensity ε univ Φ n) (x t : ℝ) :
    HasDerivAt (fun s => 4*cumulative (Φ s) x) (tangentG ε (electric Φ) n t x) t :=
  ((slice_periodic hε hη hc.1 hn t).mass x).const_mul 4

theorem charge_deriv (hc : RegularPeriodic ε η Φ) (t : ℝ) :
    HasDerivAt (electric Φ) (deriv (electric Φ) t) t :=
  (hc.1.2.2.1 t (mem_univ _)).differentiableAt.hasDerivAt

end PastFlow

end Attract

end PeriodicFronts
