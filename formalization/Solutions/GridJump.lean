module
public import Solutions.GridHardyResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The relative displacement on a pressure interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}

def RateTest.jumpOK (I : RateTest) (S : Frame) (L U : Price) (j : ℕ) :=
  let s := atGrid I.jump
  decide (I.jump ≤ base) &&
    ((1-s)*atGrid j+s*(1/S.ceiling)).le (atGrid L.plain) &&
    (atGrid I.potential.ratio).le (atGrid U.plain*S.ceiling)

theorem jump_bound (he : s ≤ 1) (hc : x ≤ c) (hp : p ≤ q)
    (ht : (1-s)*q+s*e ≤ x) : p-c ≤ s*(p-e) := by
  linarith only [hc,ht,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hp)]

theorem RateTest.jump_bound (h : Inside d f S) (hn : Near d)
    (hl : L.Bounds f c) (hu : U.Bounds f p) (hj : p ≤ val j)
    (he : I.ok S = true) (ht : I.jumpOK S L U j = true) :
    p-c ≤ val I.jump * (p-1/Ceiling.scaled d) ∧
    val I.potential.ratio ≤ p/(1/Ceiling.scaled d) := by
  simp only [RateTest.jumpOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hi,hb⟩,hr⟩ := ht
  have hx := (closed hi).2
  have hs := grid I.jump
  have ha := (((exact_one.sub hs hx).mul (grid j)).add
    (hs.mul (h.reciprocal hn (I.positive he).2.1))).le (grid L.plain) hb
  have hf := (grid I.potential.ratio).le ((grid U.plain).mul (h.ceiling hn)) hr
  refine ⟨Grid.jump_bound hx hl.1 hj ha,?_⟩
  rw [one_div,div_inv_eq_mul]
  exact hf.trans (mul_le_mul_of_nonneg_right hu.1 (Ceiling.scaled_pos hn.low).le)

end Grid

end PeriodicFronts
