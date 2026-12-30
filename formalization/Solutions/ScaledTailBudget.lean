module
public import Solutions.ScaledTailMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scaled form of the exterior energy conditions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {A₀ B₀ u₀ v₀ : ℝ}

open ShellBound WidthBound

structure Data (d : ℝ) (f : Shape) (w : ℝ → ℝ) (q m c a b s t : ℝ) : Prop where
  price : 0 < q
  floor : 0 < m
  rate : 0 ≤ c
  big : 0 < a
  small : 0 < b
  negSlope : 0 ≤ s
  posSlope : 0 ≤ t
  cap : mass f w (q/capLength d) (capLength d) ≤ gap d
  shell : Minorant f w (q/capLength d) (capLength d) m c
  shrink : Shrink c s
  stretch : Stretch c t
  excess : ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ q*Ceiling.scaled d ≤ u+capLength d ∧
    u ≤ 2*(1+f.z sLow)*(v+q*(Sweep.reach f-JointMass.tariff f)) ∧
    u+v*(1-f.z sLow) ≤ m*a
  surplus : capLength d ≤ 2*(m*b)

theorem Data.budget (hp : Recur.Peak d w G) (h : Data d (G 0) w q m c a b s t) :
    Budget d (G 0) w (q/capLength d) m c (a/capLength d) (b/capLength d) s t := by
  have hh := (cap_spec hp.near).1.1
  refine ⟨div_pos h.price hh,h.floor,h.rate,(div_pos h.big hh).le,
    (div_pos h.small hh).le,h.negSlope,h.posSlope,h.cap,h.shell,h.shrink,h.stretch,?_,?_⟩
  · obtain ⟨u,v,hu,hv,h₁,h₂,h₃⟩ := h.excess
    intro y hy
    refine linear_excess hp.near hp.speed hp.occurs 0 (div_pos h.price hh)
      (div_nonneg hu hh.le) (div_nonneg hv hh.le) ?_ ?_ ?_ hy
    · field_simp
      linarith only [h₁]
    · field_simp
      linarith only [h₂]
    field_simp
    linarith only [h₃]
  rw [← mul_div_assoc,le_div_iff₀ hh]
  linarith only [h.surplus]

end ScaledTail

end PeriodicFronts
