module
public import Solutions.GridDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Squaring the two transfer estimates for a lower projection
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

theorem transfer_square (hp : 0 < p) (hb : 0 < b) (hr : 0 < r)
    (hc : 0 < c) (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h₁ : c*x ≤ y) (h₂ : q ≤ 2*r) (h₃ : t^2*b = r*H)
    (he : p*r*(b*y) ≤ q*t*u) :
    p^2*(b^3*c^2)*x^2 ≤ 4*r*H*u^2 := by
  have ha : p*(b*(c*x)) ≤ 2*t*u := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = p*r*(b*(c*x)) := by ring
      _ ≤ p*r*(b*y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hb.le) (mul_pos hp hr).le
      _ ≤ _ := he
      _ ≤ 2*r*t*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ ht) hu
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) hb.le
  calc
    _ = (p*(b*(c*x)))^2*b := by ring
    _ ≤ _ := hs
    _ = 4*(t^2*b)*u^2 := by ring
    _ = _ := by rw [h₃]; ring

theorem lower_room (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (ho : TrialFlow.project d f w < center d f w) :
    let p := TrialFlow.project d f w
    LowerPrice.room d f w p ≤ 2*LowerPrice.length f ∧
    LowerPrice.allowance d f w p ≤ 2*LowerPrice.length f := by
  have hd : 0 ≤ LowerPrice.deficit d f w (TrialFlow.project d f w) (TrialFlow.project d f w) := by
    unfold LowerPrice.deficit
    rw [← mul_sub]
    exact (JointMass.cost_nonneg hn hf hw).trans (JointMass.below hn hf hw ho)
  have he := mul_nonneg (add_nonneg zero_le_one (hf.level low_band).1) hd
  exact ⟨sub_le_self _ he,sub_le_self _ (mul_nonneg (by norm_num) he)⟩

end Grid

end PeriodicFronts
