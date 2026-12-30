module
public import Solutions.ProbeSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrated source and drift error in the actual L¹ and field coordinates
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

open Transport
variable {n m₀ : ST} {E A R : ℝ → ℝ}

def totalCost (d ν M K : ℝ) := driftCost ν M K + 14*K*(∫ x, shell d ν x)

theorem totalCost_pos (hν : 0 < ν) (hm : 0 < M) (hk : 0 < K) (d : ℝ) :
    0 < totalCost d ν M K :=
  add_pos_of_pos_of_nonneg (by unfold driftCost; positivity)
    (mul_nonneg (by positivity) (integral_nonneg (fun _ => (shell_pos _ _ _).le)))

theorem Data.integral (h : Data d ε ν M K t E A n m₀) (hε : 0 < ε) (hν : 0 < ν)
    (hm : 0 < M) (hk : 0 < K) (R : ℝ → ℝ) (l r : ℝ)
    (hi : Integrable (diff n m₀ t))
    (hp : Continuous (Transport.price ε (diff n m₀) (drift E n m₀) (forcing E A m₀)
      (probe d ν R) (probeTime d ν R (speed ε ν A)) t))
    (hu : (∫ x, |diff n m₀ t x|) ≤ D) (hf : |E t-A t| ≤ D) :
    (∫ x in Icc l r, Transport.price ε (diff n m₀) (drift E n m₀) (forcing E A m₀)
      (probe d ν R) (probeTime d ν R (speed ε ν A)) t x) ≤
      exp (-(R t))*totalCost d ν M K*D := by
  let a := exp (-(R t))*driftCost ν M K
  let b := exp (-(R t))*(14*K*|E t-A t|)
  have ha : 0 < a := by unfold a driftCost; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have h₁ : Integrable (fun x => a*|diff n m₀ t x|) := hi.abs.const_mul _
  have h₂ : Integrable (fun x => b*shell d ν x) := (shell_int hν d).const_mul _
  have h₃ : Integrable (fun x => a*|diff n m₀ t x| + b*shell d ν x) := h₁.add h₂
  have hn := integral_nonneg (μ := volume) (fun x => (shell_pos d ν x).le)
  refine (setIntegral_mono_on hp.integrableOn_Icc h₃.integrableOn measurableSet_Icc
    (fun x _ => h.price_le hε hν hm hk R x)).trans
    ((setIntegral_le_integral h₃ (Eventually.of_forall fun x => add_nonneg
      (mul_nonneg ha.le (abs_nonneg _)) (mul_nonneg hb (shell_pos _ _ _).le))).trans ?_)
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 14*K)) (exp_pos (-(R t))).le) hn
  refine (add_le_add (mul_le_mul_of_nonneg_left hu ha.le) he).trans_eq ?_
  unfold a totalCost
  ring

end Attract

end PeriodicFronts
