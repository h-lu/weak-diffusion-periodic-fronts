module
public import Solutions.StrongFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Multiplication and the quadratic density flux in the strong norm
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

theorem Factor.mul (hf : Factor f C) (hg : Factor g K) :
    Factor (fun x => f x*g x) (6*(C*K)) := by
  have a := hf.smooth.differentiable (by norm_num)
  have b := hg.smooth.differentiable (by norm_num)
  have a' := hf.first.differentiable (by norm_num)
  have b' := hg.first.differentiable (by norm_num)
  have h₁ : deriv (fun x => f x*g x) = fun x => deriv f x*g x + f x*deriv g x :=
    funext fun x => ((a x).hasDerivAt.fun_mul (b x).hasDerivAt).deriv
  have h₂ : deriv (fun x => deriv f x*g x + f x*deriv g x) =
      fun x => (deriv (deriv f) x*g x + deriv f x*deriv g x) +
        (deriv f x*deriv g x + f x*deriv (deriv g) x) := by
    ext x
    exact (((a' x).hasDerivAt.fun_mul (b x).hasDerivAt).fun_add
      ((a x).hasDerivAt.fun_mul (b' x).hasDerivAt)).deriv
  have hck := mul_nonneg hf.nn hg.nn
  refine ⟨hf.smooth.mul hg.smooth,?_,?_,?_⟩
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hf.sup x) (hg.sup x) (abs_nonneg _) hf.nn).trans (by linarith)
  · rw [h₁]
    exact ((bound_mul_right hf.one hg.smooth.continuous hg.sup).add
      (bound_mul_left hf.smooth.continuous hf.sup hg.one)).weaken (by linarith)
  rw [h₁,h₂]
  have hc := bound_mul_left hf.first.continuous hf.point hg.one
  exact (((bound_mul_right hf.two hg.smooth.continuous hg.sup).add hc).add
    (hc.add (bound_mul_left hf.smooth.continuous hf.sup hg.two))).weaken (by linarith)

theorem JetBounds.mul (hf : JetBounds f C) (hg : Factor g K) :
    JetBounds (fun x => f x*g x) (13*(C*K)) :=
  ((hf.factor.mul hg).jet (bound_mul_right hf.zero hg.smooth.continuous hg.sup)).weaken
    (le_of_eq (by ring))

theorem secant_product (hh : JetBounds (f-g) D) (hg : Factor g H) (hd : D ≤ 1) :
    Orders (fun x => f x*(1-f x)-g x*(1-g x)) (13*(D*(3+2*H))) := by
  have hf := (((Factor.const 1).sub hg).sub hg).sub hh.factor
  have h := hh.mul (hf.weaken (show |(1:ℝ)|+H+H+2*D ≤ 3+2*H by rw [abs_one]; linarith))
  refine h.orders.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

end Strong

end Attract

end PeriodicFronts
