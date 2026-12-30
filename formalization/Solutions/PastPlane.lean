module
public import Solutions.PastSymmetry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the limiting primitive along a moving point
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

variable {A : Vector}

theorem Vector.Linear.cont_rate (h : A.Linear ε η f n) (hf : Continuous f)
    (hn : Continuous (Function.uncurry n)) :
    Continuous (Function.uncurry (A.rateG ε f n n)) :=
  (continuous_const.mul h.second).add
    (((continuous_const.mul (hf.comp continuous_fst)).mul
      ((continuous_const.sub hn).sub hn)).mul h.first) |>.add
        ((continuous_const.mul (h.charge.comp continuous_fst)).mul
          (hn.mul (continuous_const.sub hn)))

theorem Vector.Linear.path (h : A.Linear ε η f n) (hf : Continuous f)
    (hn : Continuous (Function.uncurry n)) {T₀ X₀ : ℝ → ℝ}
    (ht : HasDerivAt T₀ u t) (hx : HasDerivAt X₀ v t) :
    HasDerivAt (fun s => A.G (T₀ s) (X₀ s))
      (A.rateG ε f n n (T₀ t) (X₀ t)*u + A.h (T₀ t) (X₀ t)*v) t := by
  have hd := strict_of_partials (u := A.G) (p := (T₀ t,X₀ t))
    (v := A.rateG ε f n n) (w := A.h)
    (Eventually.of_forall fun z => (h.law z.1).mass z.2)
    (Eventually.of_forall fun z => (h.law z.1).first z.2)
    (h.cont_rate hf hn).continuousAt h.first.continuousAt
  exact hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (T₀ t,X₀ t)) t (HasDerivAt.prodMk ht hx)

theorem History.path (h : History ε η ν T s Φ n A) (hc : RegularPeriodic ε η Φ)
    (hg : HasDerivAt g v t) :
    HasDerivAt (fun r => A.G (r-s) (g r))
      (ε*A.k (t-s) (g t) + F (electric Φ t)*(1-n t (g t)-n t (g t))*A.h (t-s) (g t) +
        28*A.e (t-s)*(n t (g t)*(1-n t (g t))) + A.h (t-s) (g t)*v) t := by
  have hf : Continuous (electric (translates Φ s)) :=
    hc.1.field_cont.comp (continuous_const.add continuous_id')
  have hn : Continuous (Function.uncurry (Family.refN n s)) :=
    h.profile.smooth.continuous.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)
  refine (h.linear.path hf hn ((hasDerivAt_id' t).sub_const s) hg).congr_deriv ?_
  simp only [Vector.rateG,Family.refN,electric,translates,mul_one,show s+(t-s) = t by ring]

end PastFlow

end Attract

end PeriodicFronts
