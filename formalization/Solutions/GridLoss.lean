module
public import Solutions.GridJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An extra lower bound for the loss from the mass at the high end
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

def Frame.lossAt (S : Frame) (L U : Price) (j i : ℕ) :=
  let b := atGrid i
  let p := atGrid j
  let x := (atGrid U.scaled).outerHi S.radius.hi
  decide (S.gap.lo ≤ i ∧ S.radius.hi ≤ base ∧ 0 < U.scaled) &&
    (x+(b*p).signed).le (p*atGrid S.gap.lo+b*atGrid L.plain).signed

theorem loss_high (hx : x ≤ a) (hy : x ≤ δ) (hl : l ≤ c) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hu : p ≤ q) (hw : b ≤ v)
    (he : v+a*q ≤ q*x+a*l) : a*(p-c) ≤ p*δ-b := by
  linarith only [he,hw,mul_le_mul_of_nonneg_right hy hp,
    mul_le_mul_of_nonneg_left hl ha,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]

theorem Inside.lossAt (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hl : L.Bounds f c) (hu : U.Bounds f p) (hp : 0 < p) (hj : p ≤ val j)
    (he : S.lossAt L U j i = true) :
    val i*(p-c) ≤ UpperPrice.loss d f w p p := by
  simp only [Frame.lossAt,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨h₁,h₂,h₃⟩,hs⟩ := he
  have hz := hf.level low_band
  have hb := MassDistance.outer_ceiling hf hw (pos h₃) hu.2
    ⟨(sub_pos.mpr hz.2).le,sub_le_self _ hz.1⟩ (closed h₂) h.radius.2
  have ha := (((grid U.scaled).outerHi h₂).add ((grid i).mul (grid j)).signed).le
    (((grid j).mul (grid S.gap.lo)).add ((grid i).mul (grid L.plain))).signed hs
  exact loss_high (mono h₁) (h.gap hn).1 hl.1 hp.le (nn i) hj hb ha

end Grid

end PeriodicFronts
