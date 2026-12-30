module
public import Solutions.PastBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A strict exponential perturbation for bounded convection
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

variable {u₀ : ST}

def tilt (u : ST) (k b a c : ℝ) (t x : ℝ) := u t x + a*exp (k*x) + c*(t-b)

theorem tilt_cont (hc : Continuous (Function.uncurry u₀)) (k b a c : ℝ) :
    Continuous (Function.uncurry (tilt u₀ k b a c)) :=
  (hc.add (continuous_const.mul (continuous_const.mul continuous_snd).rexp)).add
    (continuous_const.mul (continuous_fst.sub continuous_const))

theorem tilt_jet {p q : ℝ} (h : ContactDerivatives u₀ t x p g q) (k b a c : ℝ) :
    ContactDerivatives (tilt u₀ k b a c) t x (p+c) (fun y => g y+a*(exp (k*y)*k))
      (q+a*((exp (k*x)*k)*k)) := by
  have he (y : ℝ) : HasDerivAt (fun z => exp (k*z)) (exp (k*y)*k) y := by
    simpa only [mul_one] using! ((hasDerivAt_id' y).const_mul k).exp
  constructor
  · exact ((h.time.add_const _).fun_add (((hasDerivAt_id' t).sub_const b).const_mul c)).congr_deriv
      (by rw [mul_one])
  · exact h.space.mono fun y hy => (hy.fun_add ((he y).const_mul a)).add_const _
  exact h.slope.fun_add (((he x).mul_const k).const_mul a)

theorem Homogeneous.strict (h : Homogeneous ε M u₀) (hk : 0 < k)
    (hk' : M+1 = ε*k) (ha : 0 < a) (hc : c < a*exp (k*(-R))*k)
    (ht : t ≤ 0) (hx : -R ≤ x) :
    ∃ (p : ℝ) (g : ℝ → ℝ) (q B : ℝ), ContactDerivatives (tilt u₀ k b a c) t x p g q ∧
      p < ε*q + B*g x := by
  obtain ⟨p,g,q,B,he,hb,hp⟩ := h t ht x
  have hi : c < a*exp (k*x)*k :=
    hc.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hk.le)) ha.le) hk.le)
  have hj : 1 ≤ ε*k+B := by linarith only [(abs_le.mp hb).1,hk']
  refine ⟨_,_,_,B,tilt_jet he k b a c,?_⟩
  have hh := hi.trans_le (le_mul_of_one_le_left (by positivity : 0 ≤ a*exp (k*x)*k) hj)
  linarith only [hp,hh]

end PastFlow

end Attract

end PeriodicFronts
