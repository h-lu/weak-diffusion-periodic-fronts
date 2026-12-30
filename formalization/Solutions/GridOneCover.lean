module
public import Solutions.GridWidthEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior width condition on all positive pressure drops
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
variable {D : LineTest} {width₀ : ℕ}

theorem LineTest.cover (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (hj : TrialFlow.project d (G 0) w ≤ val j)
    (he : D.ok S j width₀ rate = true) :
    PowerHardy.OneCover d (G 0) w (1/Ceiling.scaled d)
      (TrialFlow.project d (G 0) w) (val rate) (val width₀) := by
  intro x hx hd
  have hf := hp.occurs.1 0
  have hs := PowerHardy.floor_project hp
  have ht := (Ceiling.scaled_pressure hp.occurs hp.near.low hp.speed 0 (outer_mem hf hx)).le
  have hw := PowerHardy.drop_le hs (show 1/Ceiling.scaled d ≤ press (G 0) w x from ht)
  obtain ⟨hb,h₀,h₁⟩ := D.ends h hp.near hf hj he
  have hu := h.barrier hp.near hf hp.speed hb hx ((PowerHardy.drop_pos hs hd).trans_le hj)
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (nn D.tangent) two_pos.le))
  exact (width_tangent hp.near hf hp.speed hx hu _).trans (width_slide hs ⟨hd.le,hw⟩ h₀ h₁)

inductive WidthTest where
  | cap
  | line (test : LineTest)

def WidthTest.ok (A : WidthTest) (S : Frame) (j width rate : ℕ) :=
  match A with
  | .cap => decide (rate = 0 ∧ S.cap.hi ≤ width)
  | .line test => test.ok S j width rate

theorem WidthTest.cover {A : WidthTest} (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (hj : TrialFlow.project d (G 0) w ≤ val j)
    (he : A.ok S j width₀ rate = true) :
    PowerHardy.OneCover d (G 0) w (1/Ceiling.scaled d)
      (TrialFlow.project d (G 0) w) (val rate) (val width₀) := by
  cases A with
  | cap =>
    simp only [WidthTest.ok,decide_eq_true_eq] at he
    intro x hx _
    rw [he.1,zero,zero_mul,sub_zero,mul_one]
    exact (CutCost.width_mem hp.near (hp.occurs.1 0) hp.speed hx).2.2.trans (h.cap.upper he.2)
  | line test => exact test.cover hp h hj he

end Grid

end PeriodicFronts
