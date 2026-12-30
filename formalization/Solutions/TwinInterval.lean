module
public import Solutions.TwinFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounded offsets from the start of a full turn of the primary trajectory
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

namespace Coupling

def start (H : Coupling d) (n : ℤ) := H.P.hit (2*n)
def middle (H : Coupling d) (n : ℤ) := H.P.hit (2*n+1)
def finish (H : Coupling d) (n : ℤ) := H.P.hit (2*(n+1))

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem order (n : ℤ) : H.start n < H.middle n ∧ H.middle n < H.finish n :=
  ⟨h₀.fst.step _,h₀.fst.inc (by omega)⟩

theorem start_lt (n : ℤ) : H.start n < H.finish n := (h₀.order n).1.trans (h₀.order n).2

theorem span (n : ℤ) : H.finish n-H.start n ≤ 2*W.long := by
  have ha : H.middle n-H.start n ≤ W.long := (h₀.fst.turn n).1.2
  have hb : H.finish n-H.middle n ≤ W.long := (h₀.fst.turn n).2.1.2
  linarith only [ha,hb]

theorem cover (t : ℝ) : ∃ n, t ∈ Icc (H.start n) (H.finish n) := by
  obtain ⟨j,hl,hr⟩ := h₀.fst.contains t
  obtain ⟨n,rfl|rfl⟩ := even_or_odd j
  · exact ⟨n,hl,hr.le.trans (h₀.order n).2.le⟩
  rw [show 2*n+1+1=2*(n+1) by ring] at hr
  exact ⟨n,(h₀.order n).1.le.trans hl,hr.le⟩

end Good
end Coupling

namespace Family

def start (A : Family d) (N : ℕ → ℤ) (i : ℕ) := (A.H i).start (N i)
def middle (A : Family d) (N : ℕ → ℤ) (i : ℕ) := (A.H i).middle (N i)
def finish (A : Family d) (N : ℕ → ℤ) (i : ℕ) := (A.H i).finish (N i)

namespace Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem during (ht : ∀ i, T i ∈ Icc (A.start N i) (A.finish N i)) :
    Offset (A.start N) T (2*W.long) :=
  Eventually.of_forall fun i => ⟨(ht i).1,(sub_le_sub (ht i).2 le_rfl).trans
    ((h₀.good i).span (N i))⟩

theorem complete (N : ℕ → ℤ) : Offset (A.start N) (A.finish N) (2*W.long) :=
  h₀.during fun i => ⟨((h₀.good i).start_lt _).le,le_rfl⟩

theorem preceding (T : ℕ → ℝ) : ∃ N : ℕ → ℤ, Offset (A.start N) T (2*W.long) := by
  choose N hn using fun i => (h₀.good i).cover (T i)
  exact ⟨N,h₀.during hn⟩

end Valid
end Family

end Twin

end PeriodicFronts
