module
public import Solutions.GridBalanced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the pivot radius on the lower branch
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

theorem pivot_floor (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hl : L.Bounds f (center d f w)) (he : L.widthOK S n = true) :
    val n ≤ 1-pivot d f w := by
  simp only [Price.widthOK,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨_,h₂⟩,h₃⟩ := he
  obtain ⟨hi,hs,hc⟩ := h.outside_high hn (grid L.plain) h₃
  have ht := center_pos hn hf hw
  have hn' := closed hi
  have hu := (MassDistance.outer_ceiling hf hw hs hl.2 hn' hn' le_rfl).trans
    (hc.trans (mul_le_mul_of_nonneg_right hl.1 hn.1.le))
  have hb := le_of_mul_le_mul_left hu ht
  rw [← pivot_mass hn hf hw] at hb
  have hz := pivot_mem hn hf hw
  exact (mass_inc hf hw ht).le_iff_le (within_strip strip_one hn')
    (within_strip strip_one ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩) |>.mp hb

theorem radius_below (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : TrialFlow.project d (G 0) w < center d (G 0) w)
    (hl : L.Bounds (G 0) (center d (G 0) w)) (he : L.widthOK S n = true) :
    val n ≤ JointMass.radius d (G 0) w := by
  have hf := hp.occurs.1 0
  have hs := (order_below hp.near hf hp.speed ho).1
  rw [JointMass.radius,min_eq_right (sub_le_sub_left hs 1)]
  exact pivot_floor h hp.near hf hp.speed hl he

theorem pivot_skip (ha : F.ok S = true) (he : F.price.widthOK S n = true)
    (hi : S.radius.hi < n) : NoLower S := by
  intro d w G hp h ho
  have hh := radius_below hp h ho (F.bound hp h ha) he
  exact (strict hi).not_ge (hh.trans ((min_le_left _ _).trans h.radius.2))

end Grid

end PeriodicFronts
