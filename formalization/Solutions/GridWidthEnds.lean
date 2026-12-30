module
public import Solutions.GridWidthLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Checking the two ends of the width estimate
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

structure LineTest where
  bound : ℕ
  tangent : ℕ

def LineTest.line (A : LineTest) (S : Frame) (P : Band) :=
  let u := atGrid A.bound
  let v := atGrid A.tangent
  P*(S.gap+S.tariff*(u*u))+S.radius.scale 1 2+(v*v).scale 1 4

def LineTest.ok (A : LineTest) (S : Frame) (j width rate : ℕ) :=
  let b := (1+(atGrid A.tangent).scale 1 2)*atGrid width
  decide (0 < S.ceiling.lo ∧ rate ≤ base) && S.barrier j A.bound &&
  (A.line S (atGrid j)).le b &&
  (A.line S (1/S.ceiling)).le (b*(1-atGrid rate))

variable {D : LineTest} {width₀ : ℕ}

theorem LineTest.line_hit (h : Inside d f S) (hn : Near d) (hp : Hit P p) :
    Hit (D.line S P) (widthLine d f (val D.bound) (val D.tangent) p) := by
  have ha := h.radius.quot 2
  have hb := (grid D.tangent).sq.quot 4
  norm_num only [Nat.cast_ofNat] at ha hb
  exact ((hp.mul ((h.gap hn).add (h.tariff.mul (grid D.bound).sq))).add ha).add hb

theorem LineTest.ends (h : Inside d f S) (hn : Near d) (hf : f.Valid d)
    (hj : p ≤ val j) (he : D.ok S j width₀ rate = true) :
    S.barrier j D.bound = true ∧
    widthLine d f (val D.bound) (val D.tangent) p ≤ (1+val D.tangent/2)*val width₀ ∧
    widthLine d f (val D.bound) (val D.tangent) (1/Ceiling.scaled d) ≤
      (1+val D.tangent/2)*val width₀*(1-val rate) := by
  simp only [LineTest.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hc,hr⟩,hw⟩,hl⟩,hu⟩ := he
  have ht := (grid D.tangent).quot 2
  rw [Nat.cast_ofNat] at ht
  have hb := (exact_one.add ht).mul (grid width₀)
  have h₀ := (D.line_hit h hn (grid j)).le hb hl
  have h₁ := (D.line_hit h hn (h.reciprocal hn hc)).le
    (hb.mul (exact_one.sub (grid rate) (closed hr).2)) hu
  exact ⟨hw,(add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right hj
    (reserve_pos hn hf _).le) _) _).trans h₀,h₁⟩

end Grid

end PeriodicFronts
