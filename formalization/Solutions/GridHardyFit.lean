module
public import Solutions.GridHardyCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform admissibility of a family of Hardy potentials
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

structure FamilyFit (l τ m a k : ℝ) : Prop where
  start : 1 ≤ l
  rate : τ ∈ Icc (0:ℝ) 1
  mass : 0 ≤ m
  steep : τ*m ≤ 2
  gain : 0 ≤ k
  cubic : CubicFit l τ m a k

theorem FamilyFit.scaled (h : FamilyFit l τ m a k) (hθ : θ ∈ Icc (0:ℝ) 1) :
    PowerHardy.Fits l τ (m*θ) a 0 (k*θ) := by
  have he := (mul_le_of_le_one_right (mul_nonneg h.rate.1 h.mass) hθ.2).trans h.steep
  rw [mul_assoc] at he
  refine ⟨h.start,h.rate,mul_nonneg h.mass hθ.1,he,mul_nonneg h.gain hθ.1,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.cubic
  refine (cubic_scaled (zero_le_one.trans h.start) (mul_nonneg h.rate.1 (sq_nonneg m))
    hθ h₁ h₂ h₃ h₄ hx).trans_eq ?_
  unfold PowerHardy.poly
  ring

theorem FamilyFit.apply (h : FamilyFit l τ m a k) (hl : l ≤ r)
    (hθ : θ ∈ Icc (0:ℝ) 1) : PowerHardy.Fits r τ (m*θ) a 0 (k*θ) := by
  have hh := h.scaled hθ
  exact PowerHardy.enlarge hh hl le_rfl h.rate.2 hh.steep

structure Potential where
  ratio : ℕ
  rate : ℕ
  mass : ℕ
  bend : ℕ
  gain : ℕ

def Potential.ok (A : Potential) :=
  let l := atGrid A.ratio
  let τ := atGrid A.rate
  let m := atGrid A.mass
  let a := atGrid A.bend
  let k := atGrid A.gain
  let u := 2*m*(1-a)
  let v := τ*(m*m)
  let s := a-a*a
  let t := 2*m*a*τ
  let w := τ*(a*a)
  decide (base ≤ A.ratio ∧ A.rate ≤ base ∧ A.bend ≤ base) &&
  (τ*m).le 2 && k.le (l*u) &&
  dominatesOK ((1+2*l)*v) ((1+2*l)*u+l*t) (l*s) (3*k) &&
  dominatesOK ((2+l)*v) ((2+l)*u+(1+l)*t) ((1+l)*s+l*w) (3*k) &&
  dominatesOK v (u+t) (s+w) k

end Grid

end PeriodicFronts
