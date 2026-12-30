module
public import Solutions.Clocks
public import Solutions.InverseFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interleaving the doubly infinite sequences of first arrivals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

def side (n : ℤ) : ℝ := if n%2 = 0 then -1 else 1
def weave (left right : ℤ → ℝ) (n : ℤ) := if n%2 = 0 then left (n/2) else right (n/2)

theorem even_or_odd (n : ℤ) : ∃ j : ℤ, n = 2*j ∨ n = 2*j+1 := by
  exact ⟨n/2,by omega⟩

theorem side_left (n : ℤ) : side (2*n) = -1 := by unfold side; split <;> first | rfl | omega
theorem side_right (n : ℤ) : side (2*n+1) = 1 := by unfold side; split <;> first | rfl | omega

theorem weave_left (left right : ℤ → ℝ) (n : ℤ) : weave left right (2*n) = left n := by
  unfold weave
  rw [show 2*n/2 = n by omega]
  split
  · rfl
  omega

theorem weave_right (left right : ℤ → ℝ) (n : ℤ) : weave left right (2*n+1) = right n := by
  unfold weave
  rw [show (2*n+1)/2 = n by omega]
  split
  · omega
  rfl

structure Series (d : ℝ) where
  Y : ℝ → X d
  Q : Positions
  z : ℝ → ℝ
  hit : ℤ → ℝ

namespace Series
variable {P Q : Series d}

def leg (P : Series d) (n : ℤ) : Leg d := ⟨P.Y,P.Q,P.z,P.hit n,P.hit (n+1)⟩
def legSet (P : Series d) (n : ℤ) := Icc (P.hit n) (P.hit (n+1))
def turnSet (P : Series d) (n : ℤ) := Icc (P.hit (2*n)) (P.hit (2*(n+1)))

structure Legal (P : Series d) (W : Window) (ε η : ℝ) : Prop where
  alt : Alternating W ε η P.Y
  inv : InverseFlow ε P.Y P.Q P.z
  turn : ∀ n : ℤ, Turn W ε η P.Y (P.hit (2*n)) (P.hit (2*n+1)) (P.hit (2*(n+1)))

theorem exists_of_alt (ha : Alternating W ε η Y) (he : 0 < ε) (hη : 0 < η) :
    ∃ P : Series d, P.Y = Y ∧ P.Legal W ε η := by
  obtain ⟨Q,z,h⟩ := inverse_goal d ε η he hη Y ha.1 ha.2.1
  obtain ⟨u,v,hv⟩ := ha.2.2.1
  refine ⟨⟨Y,Q,z,weave u v⟩,rfl,ha,h,fun n => ?_⟩
  simp only [weave_left,weave_right]
  exact hv n

namespace Legal
variable (h₀ : P.Legal W ε η)
include h₀

theorem on (n : ℤ) : (P.leg n).On W ε η (side n) := by
  refine ⟨h₀.alt,h₀.inv,?_⟩
  obtain ⟨j,rfl|rfl⟩ := even_or_odd n
  · exact Or.inl ⟨side_left _,_,h₀.turn j⟩
  refine Or.inr ⟨side_right _,P.hit (2*j),?_⟩
  simp only [leg,show 2*j+1+1 = 2*(j+1) by ring]
  exact h₀.turn j

theorem duration (n : ℤ) : P.hit (n+1) - P.hit n ∈ Icc W.short W.long := by
  obtain ⟨j,rfl|rfl⟩ := even_or_odd n
  · exact (h₀.turn j).1
  rw [show 2*j+1+1 = 2*(j+1) by ring]
  exact (h₀.turn j).2.1

theorem step (n : ℤ) : P.hit n < P.hit (n+1) :=
  sub_pos.mp (W.pos.trans_le (h₀.duration n).1)

theorem inc : StrictMono P.hit := strictMono_int_of_lt_succ h₀.step

theorem contains (t : ℝ) : ∃ n, t ∈ Ico (P.hit n) (P.hit (n+1)) :=
  chain_bracket W.pos (fun n => (h₀.duration n).1) t

theorem start (n : ℤ) : P.hit n ∈ P.legSet n := left_mem_Icc.mpr (h₀.step n).le

theorem stop (n : ℤ) : P.hit (n+1) ∈ P.legSet n := right_mem_Icc.mpr (h₀.step n).le

theorem adjacent (h₁ : t ∈ P.legSet n₁) (h₂ : t ∈ P.legSet n₂) (hn : n₁ < n₂) :
    n₂ = n₁+1 ∧ t = P.hit n₂ := by
  have hu := h₀.inc.le_iff_le.mp (h₂.1.trans h₁.2)
  have he : n₂ = n₁+1 := by omega
  exact ⟨he,le_antisymm (h₁.2.trans_eq (congrArg P.hit he.symm)) h₂.1⟩

end Legal
end Series

end Twin

end PeriodicFronts
