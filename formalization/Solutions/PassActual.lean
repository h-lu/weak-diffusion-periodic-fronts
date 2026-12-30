module
public import Solutions.PassEntryError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transfer of the landing bounds to independently selected physical histories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

def levelC (k K : ℝ) := 14*viewC k K

theorem levelC_pos (hk : 0 < k) (hK : 0 < K) : 0 < levelC k K :=
  mul_pos (by norm_num) (viewC_pos hk hK)

theorem physical_comparison (hr : Ready d W k K ε η) (hs : Ready d V k K ε η)
    (hp : P.On W ε η i) (hq : Q.On V ε η i)
    (h : Pair (k/2) η (arc i P) (arc i Q) a b c e j o f)
    (hm : ∀ t ∈ Icc P.start P.stop, size P Q t (f t) ≤ M) :
    Comparison (k/2) (levelC k K) M η (arc i P) (arc i Q) a b c e j o f := by
  have h₁ := hr.frame hp
  have h₂ := hs.frame hq
  have hh := (h₁.read 0).data
  exact ⟨h,levelC_pos hh.pos hh.M_pos,(h₁.size_nn h₂ P.start (f P.start)).trans
    (hm P.start (left_mem_Icc.mpr h.fst.order.le)),
    fun t ht => h₁.drivers h₂ (side_of_on hp) hr.2.1 hr.2.2.1 (hm t ht)⟩

theorem physical_budget (hi : Side i) (P Q : Leg d) (M : ℝ) :
    budget (arc i P) (arc i Q) M = |sensor P.Y P.start-sensor Q.Y Q.start|+M := by
  rw [budget,entry,z_gap hi,abs_sub_comm]
  rfl

theorem physical_exit (hi : Side i)
    (h : Land m C M η (arc i P) (arc i Q) a b c e j o f) :
    |sensor P.Y a-sensor Q.Y e| ≤ 2*exitC m C*η*(|sensor P.Y P.start-sensor Q.Y Q.start|+M) := by
  have hh := h.at_exit
  rw [gapZ,h.join,z_gap hi,abs_sub_comm,physical_budget hi] at hh
  exact hh

theorem physical_size (h₁ : Frame k K ε η P) (h₂ : Frame k K ε η Q) (f : ℝ → ℝ) :
    (∀ t ∈ Icc P.start P.stop,
      SizeFinite (3/4) (fun y => centered Q.Q (f t) y-centered P.Q t y)) ∧
    BddAbove ((fun t => size P Q t (f t)) '' Icc P.start P.stop) := by
  refine ⟨fun _ _ => (h₁.finite h₂ _ _).1,2*K*(1/weight)+2*K,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact (h₁.finite h₂ t (f t)).2

end Passage

end PeriodicFronts
