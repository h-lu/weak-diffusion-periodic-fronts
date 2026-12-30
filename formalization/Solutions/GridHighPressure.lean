module
public import Solutions.GridLossChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ruling out excessive projected pressure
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

def Frame.distanceHigh (S : Frame) (j : ℕ) :=
  decide (S.crossing.hi < base) &&
  (distBand S.crossing).le (atGrid j*S.mass)

def Frame.highOK (S : Frame) (j : ℕ) :=
  S.distanceHigh j || S.projectHigh j

theorem Inside.high (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w) (he : S.highOK j = true) :
    TrialFlow.project d (G 0) w ≤ val j := by
  have hf := hp.occurs.1 0
  simp only [Frame.highOK,Frame.distanceHigh,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at he
  rcases he with ⟨hi,ht⟩|hx
  · have hh := ((h.crossing hf).distance hi).le ((grid j).mul (h.mass hp.near)) ht
    have hz := (order_above hp.near hf hp.speed ho).2
    have hv := project_pos (d := d) hf hp.speed
    apply le_of_mul_le_mul_right _ (scaled_pos hp.near)
    exact (mul_le_mul_of_nonneg_left hz hv.le).trans
      ((content_window hf hp.speed hv (hf.level low_band)).1.trans hh)
  exact (h.projectHigh hp.near hf hp.speed ho hx).le

def Frame.closeLow (S : Frame) (j : ℕ) :=
  S.outsideLow (atGrid j) (upMul j S.reach.hi) S.radius.lo

theorem Inside.closeLow (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (he : S.closeLow j = true) : val j < TrialFlow.project d (G 0) w := by
  have hf := hp.occurs.1 0
  have hv := project_pos (d := d) hf hp.speed
  have hz := hf.level low_band
  obtain ⟨hi,ht⟩ := h.outside_low hp.near (grid j) he
  by_contra! hx
  have hm := MassDistance.outer_floor hf hp.speed hv
    (mul_high (Sweep.reach_pos hf).le hx h.reach.2) (closed hi)
    ⟨(sub_pos.mpr hz.2).le,sub_le_self _ hz.1⟩ h.radius.1
  have hw := (mul_le_mul_of_nonneg_right hx hp.near.1.le).trans (ht.trans hm)
  exact (sub_nonpos.mpr hw).not_gt
    ((mul_pos (coefficient_pos hp.near hf hp.speed) (sub_pos.mpr ho)).trans_le
      (loss_base hp ho))

end Grid

end PeriodicFronts
