module
public import Solutions.SecantClassical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The nonlinear difference obeys the required divergence form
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

variable {n m₀ : ST} {Z : ℝ → X d}

theorem Positive.law (hn : Positive ε Y n) (hm : Positive ε Z m₀) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => diff n m₀ u x)
      (Transport.rate ε (diff n m₀) (drift (electric Y) n m₀)
        (forcing (electric Y) (electric Z) m₀) t x) t := by
  refine ((hn.time t ht x).sub (hm.time t ht x)).congr_deriv ?_
  rw [Transport.rate,diff_two hn.reg hm.reg ht,diff_one hn.reg hm.reg ht,
    drift_one hn.reg hm.reg _ ht]
  simp only [pdeRate,Function.comp_apply,F,diff,drift,velocity,forcing,input]
  ring

theorem Positive.drift (hn : Positive ε Y n) (hm : Positive ε Z m₀) (hε : 0 < ε) :
    Transport.Drift ε (diff n m₀) (Attract.drift (electric Y) n m₀)
      (forcing (electric Y) (electric Z) m₀) := by
  obtain ⟨hb,hx,hd⟩ := drift_reg hn.reg hm.reg hn.field
  refine ⟨hε,diff_reg hn.reg hm.reg,hb,hx,hd,forcing_reg hm.reg hn.field hm.field,
    fun _ => hn.law hm,?_,?_⟩
  · intro t ht
    exact (difference_integrable (base (Y t)) (base (Z t))).congr (hn.delta hm ht).symm
  · intro t ht
    have h₁ := hn.ends t ht
    have h₂ := hm.ends t ht
    have h₃ := hn.slope t ht
    have h₄ := hm.slope t ht
    rw [diff_one hn.reg hm.reg ht]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa only [sub_zero] using! h₁.1.sub h₂.1
    · simpa only [sub_self] using! h₁.2.sub h₂.2
    · simpa only [sub_zero] using! h₃.1.sub h₄.1
    · simpa only [sub_zero] using! h₃.2.sub h₄.2

end Attract

end PeriodicFronts
