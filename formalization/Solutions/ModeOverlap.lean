module
public import Solutions.ModeSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the change of the aligning constants at a shared endpoint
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

def Fits (P J : Mode) (C b t : ℝ) :=
  |P.e t - b*J.e t| ≤ C ∧
  ∀ x ∈ openLevels, |P.G t x - b*J.G t x| ≤ C*√(B x)

theorem overlap (ha : |u - a*x| ≤ C) (hb : |u - b*x| ≤ C) :
    |a-b| * |x| ≤ 2*C := by
  rw [← abs_mul,sub_mul]
  have hl := abs_sub_le (a*x) u (b*x)
  rw [abs_sub_comm (a*x) u] at hl
  linarith only [hl,ha,hb]

theorem Fits.bound (h : P.Fits J C b t) (hy : y ∈ openLevels) (hC : 0 ≤ C) :
    |P.G t y - b*J.G t y| ≤ C :=
  (h.2 y hy).trans (mul_le_of_le_one_right hC (sqrt_le_one.mpr (B_le_one y)))

theorem Fits.gap (ha : P.Fits J C a t) (hb : P.Fits J C b t) (hC : 0 ≤ C)
    (hy : y ∈ openLevels) (hm : 0 < m) (h : m ≤ |J.e t|+|J.G t y|) :
    |a-b| ≤ 4*C/m := by
  apply (le_div_iff₀ hm).mpr
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add (overlap ha.1 hb.1) (overlap (ha.bound hy hC) (hb.bound hy hC))).trans_eq
    (by ring)

theorem Aligned.steps (h : P.Aligned T s J) (hT : 0 < T) (hs : J.SpeedBand Z)
    (hz : ∀ t, Z t ∈ openLevels) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∃ b : ℕ → ℝ, ∀ j : ℕ,
      (∀ t, j*T+(t-s) ∈ Icc 0 T → P.Fits J C (b j) t) ∧ |b (j+1)-b j| ≤ M := by
  obtain ⟨m,_,hm,hh⟩ := hs
  obtain ⟨C,hC,hu⟩ := h
  choose b hb using hu
  refine ⟨C,4*C/m,hC,by positivity,b,fun j => ⟨hb j,?_⟩⟩
  let u := s-j*T
  have h₀ : P.Fits J C (b j) u :=
    hb _ _ (by unfold u; constructor <;> linarith only [hT])
  have h₁ : P.Fits J C (b (j+1)) u :=
    hb _ _ (by unfold u; rw [Nat.cast_succ]; constructor <;> linarith only [hT])
  exact h₁.gap h₀ hC.le (hz u) hm (hh u).1

end Mode


end PastFlow

end Attract

end PeriodicFronts
