module
public import Solutions.PastTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Limit of the physical differences referred to another moving phase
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

namespace Family
variable {P : Family d}

theorem Valid.residual_field (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hz : Tendsto θ horizon (𝓝 z)) (t : ℝ) :
    Tendsto (fun i => (electric (P.Y i) t - electric Φ (P.phase i + t + P.a i * θ i))/P.a i)
      horizon (𝓝 ((P.linear Φ n).e t - z*deriv (electric Φ) (P.center+t))) := by
  have he := moving_quotient (charge_deriv hc) (continuousOn_univ.mp hc.1.2.1)
    h.pos h.small (h.shift.add_const t) hz
  refine (((h.control hε hη hc hn).field t).sub he).congr fun i => ?_
  change (electric (P.Y i) t-electric Φ (P.phase i+t))/P.a i - _ = _
  rw [← sub_div,sub_sub_sub_cancel_right]

theorem Valid.residual_mass (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hs : ContDiff ℝ ∞ (Function.uncurry n)) (hz : Tendsto θ horizon (𝓝 z)) (t x : ℝ) :
    Tendsto (fun i => primitiveGap (P.Y i t) (Φ (P.phase i + t + P.a i * θ i)) x/P.a i)
      horizon (𝓝 ((P.linear Φ n).G t x - z*tangentG ε (electric Φ) n (P.center+t) x)) := by
  have ht : Continuous (fun s => tangentG ε (electric Φ) n s x) :=
    (tangent_cont hc.1.field_cont hs ε).comp (continuous_id'.prodMk continuous_const)
  have he := moving_quotient (tangent_deriv hε hη hc hn x) ht h.pos h.small
    (h.shift.add_const t) hz
  refine (((h.control hε hη hc hn).mass t x).sub he).congr fun i => ?_
  change primitiveGap (P.Y i t) (Φ (P.phase i+t)) x/P.a i - _ = _
  unfold primitiveGap
  ring

end Family

end PastFlow

end Attract

end PeriodicFronts
