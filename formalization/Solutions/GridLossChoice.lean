module
public import Solutions.GridLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using the stronger certified lower bound for the loss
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

def Frame.lossOK (S : Frame) (L U : Price) (j i : ℕ) :=
  decide (i ≤ (S.coefficient S.radius.lo).lo) || S.lossAt L U j i

theorem loss_base (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w) :
    let p := TrialFlow.project d (G 0) w
    coefficient d (G 0) w*(p-center d (G 0) w) ≤ UpperPrice.loss d (G 0) w p p := by
  have hf := hp.occurs.1 0
  have he := (displacement hp.near hf hp.speed).trans (JointMass.above hp.near hf hp.speed ho)
  rw [abs_of_pos (sub_pos.mpr ho),mul_sub (TrialFlow.project d (G 0) w)] at he
  exact he

theorem Inside.lossOK (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hl : L.Bounds (G 0) (center d (G 0) w))
    (hu : U.Bounds (G 0) (TrialFlow.project d (G 0) w))
    (hj : TrialFlow.project d (G 0) w ≤ val j) (he : S.lossOK L U j i = true) :
    let p := TrialFlow.project d (G 0) w
    val i*(p-center d (G 0) w) ≤ UpperPrice.loss d (G 0) w p p := by
  have hf := hp.occurs.1 0
  simp only [Frame.lossOK,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with ha|ha
  · have hx := (mono ha).trans (h.coefficient hp.near (radius_above hp h ho))
    exact (mul_le_mul_of_nonneg_right hx (sub_pos.mpr ho).le).trans (loss_base hp ho)
  exact h.lossAt hp.near hf hp.speed hl hu (project_pos hf hp.speed) hj ha

end Grid

end PeriodicFronts
