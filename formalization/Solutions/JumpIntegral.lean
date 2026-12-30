module
public import Solutions.JumpCost
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The integrated bound for the signed squared differences
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Green Stationary
variable {g u v : ℝ → ℝ} {C : ℝ}

def chargeDensity (f : Shape) (w v : ℝ → ℝ) (y : ℝ) :=
  61/100*share v (U f w) y + 1/3*distance y + 1/8*share v (V f w) y

def variation (f : Shape) (w v u : ℝ → ℝ) (y : ℝ) :=
  v y * act f w y (jump f u y)

namespace Law
variable (h : Law d f w v)
include h

theorem charge_mass : IntegrableOn (chargeDensity f w v) levels ∧
    (∫ y in levels, chargeDensity f w v y) ≤ 97/100 := by
  have hu : IntegrableOn (share v (U f w)) levels := h.U_int.div_const _
  have hv : IntegrableOn (share v (V f w)) levels := h.V_int.div_const _
  have hl := hu.const_mul (61/100:ℝ)
  have hm := distance_integral.1.const_mul (1/3:ℝ)
  have hr := hv.const_mul (1/8:ℝ)
  refine ⟨(hl.add hm).add hr,?_⟩
  unfold chargeDensity
  refine (integral_add (hl.add hm) hr).trans_le ?_
  simp only [Pi.add_apply]
  rw [integral_add hl hm,integral_const_mul,integral_const_mul,integral_const_mul,
    share_total h.U_mass,share_total h.V_mass,distance_integral.2]
  linarith only [Real.log_two_lt_d9]

theorem jump_lower (hs : Slice u g C) (hi : IntegrableOn (variation f w v u) levels) :
    -(97/100)*energy v u ≤ ∫ y in levels, variation f w v u y := by
  obtain ⟨ha,hb⟩ := h.charge_mass
  have he := setIntegral_mono_on (ha.mul_const (-energy v u)) hi measurableSet_Ico
    (fun y hy => show chargeDensity f w v y * -energy v u ≤ variation f w v u y by
      rw [mul_neg,← neg_mul]
      exact h.cost hs hy)
  rw [integral_mul_const] at he
  linarith only [he,mul_le_mul_of_nonneg_right hb (h.energy_nonneg u)]

end Law

end Reset

end PeriodicFronts
