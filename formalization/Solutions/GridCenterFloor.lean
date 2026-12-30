module
public import Solutions.GridPriceOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two simultaneous lower bounds on the center pressure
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

structure CenterFloor where
  price : Price
  cut : ℕ
  radius : ℕ
  otherCut : ℕ
  otherRadius : ℕ

def CenterFloor.ok (A : CenterFloor) (S : Frame) :=
  A.price.ok && decide (0 < S.reach.lo) &&
  S.centerLow (atGrid A.price.plain) (upMul A.price.plain S.reach.hi) A.cut A.radius &&
  S.centerLow (atGrid A.price.scaled/S.reach) A.price.scaled A.otherCut A.otherRadius

theorem Inside.scale (h : Inside d f S) (hf : f.Valid d) (hw : Speed w)
    (hi : 0 < i) (hj : 0 < S.reach.lo) (hn : Near d)
    (he : S.centerLow (atGrid i/S.reach) i j n = true) :
    val i ≤ center d f w * Sweep.reach f := by
  have hd := Sweep.reach_pos hf
  apply (div_le_iff₀ hd).mp
  exact h.center_low hn hf hw ((grid i).div h.reach hj) (div_pos (pos hi) hd)
    (div_mul_cancel₀ _ hd.ne').le he

theorem CenterFloor.bound {A : CenterFloor} (hp : Recur.Peak d w G)
    (h : Inside d (G 0) S) (he : A.ok S = true) :
    A.price.Bounds (G 0) (center d (G 0) w) := by
  simp only [CenterFloor.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨h₀,hd⟩,hl⟩,hu⟩ := he
  have hf := hp.occurs.1 0
  exact ⟨h.center_low hp.near hf hp.speed (grid _) (Price.pos h₀).1
      (mul_high (Sweep.reach_pos hf).le le_rfl h.reach.2) hl,
    h.scale hf hp.speed (of_decide_eq_true h₀).2 hd hp.near hu⟩

end Grid

end PeriodicFronts
