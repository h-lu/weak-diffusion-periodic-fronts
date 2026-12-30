module
public import Solutions.GridFrameSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A verified subdivision tree for peak exclusion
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
variable {i j n o : ℕ} {P Q R : Band} {S : Frame}

inductive Tiling where
  | leaf (bound : ℕ) (data : Box)
  | cap (endpoint : ℕ) (left right : Tiling)
  | radius (endpoint : ℕ) (left right : Tiling)
  | reach (endpoint : ℕ) (left right : Tiling)
  | restrict (range : Band) (child : Tiling)
  | empty

def Tiling.ok : Tiling → Frame → Bool
  | .leaf o data, S => data.test S o
  | .cap n a b, S =>
      decide (n ≤ base) && a.ok ⟨⟨S.cap.lo,n⟩,S.radius,S.reach⟩ &&
      b.ok ⟨⟨n,S.cap.hi⟩,S.radius,S.reach⟩
  | .radius n a b, S =>
      a.ok ⟨S.cap,⟨S.radius.lo,n⟩,S.reach⟩ && b.ok ⟨S.cap,⟨n,S.radius.hi⟩,S.reach⟩
  | .reach n a b, S =>
      a.ok ⟨S.cap,S.radius,⟨S.reach.lo,n⟩⟩ && b.ok ⟨S.cap,S.radius,⟨n,S.reach.hi⟩⟩
  | .restrict r a, S =>
      let V : Frame := ⟨S.cap,S.radius,r⟩
      V.reachOK && a.ok V
  | .empty, S => decide (S.cap.hi < S.radius.lo)

theorem Tiling.exclude {A : Tiling} (he : A.ok S = true) : Excluded S := by
  induction A generalizing S with
  | leaf o data => exact data.checked he
  | cap n a b ha hb =>
    simp only [Tiling.ok,Bool.and_eq_true,decide_eq_true_eq] at he
    exact separate_cap (ha he.1.2) (hb he.2) he.1.1
  | radius n a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
    exact separate_radius (ha h₁) (hb h₂)
  | reach n a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
    exact join_reach (ha h₁) (hb h₂)
  | restrict r a ha =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
    exact separate_reach (ha h₂) h₁
  | empty =>
    simp only [Tiling.ok,decide_eq_true_eq] at he
    exact impossible_radius he

end Grid

end PeriodicFronts
