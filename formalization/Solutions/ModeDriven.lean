module
public import Solutions.ModePeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Control of a primitive by the exponential envelope of its field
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


namespace Mode

def Decay (P : Mode) (l r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ t ∈ Icc l r, ∀ x ∈ openLevels, |P.G t x| ≤ K*√(B x)

theorem Equation.driven (hp : P.Equation ε η s E Q Z) (hb : P.Decay l r)
    (hε : 0 < ε) (hL : 7 ≤ L) (hC : 0 ≤ C) (h₀ : ∀ x ∈ openLevels, P.G l x = 0)
    (he : ∀ t ∈ Icc l r, |P.e t| ≤ exp (L*t)*C) :
    ∀ t ∈ Icc l r, ∀ x ∈ openLevels, |P.G t x| ≤ exp (L*t)*C := by
  obtain ⟨K,hh⟩ := hb
  refine primitive_barrier (m₀ := fun t _ => exp (L*t)*C) (hp.cont _)
    ((continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).continuousOn hh
    (fun _ _ _ _ => by positivity) (fun x hx => ?_) ?_
  · rw [h₀ x hx,abs_zero]
    positivity
  intro t ht x hx
  have hd := (((hasDerivAt_id' t).const_mul L).exp.mul_const C).hasDerivWithinAt (s := Iic t)
  refine ⟨hp.space t,contDiffOn_const,_,_,ε*inverseSlope Q t x ^ 2,(hp.primitive t hx).hasDerivWithinAt,
    hd,mul_nonneg hε.le (sq_nonneg _),?_⟩
  rw [add_sub_cancel_left]
  simp only [deriv_const',mul_zero,sub_zero,abs_mul,abs_of_pos (B_pos hx),
    abs_of_pos (show (0:ℝ) < 7 by norm_num)]
  calc
    _ ≤ 7 * (exp (L*t)*C) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (he t (Ioo_subset_Icc_self ht))
        (by norm_num)) (B_le_one x) (B_pos hx).le (by positivity)
    _ ≤ L * (exp (L*t)*C) * 1 := by gcongr
    _ = _ := by ring

end Mode


end PastFlow

end Attract

end PeriodicFronts
