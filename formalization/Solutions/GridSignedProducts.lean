module
public import Solutions.GridMassBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Multiplication by a nonnegative factor and choice of a signed coefficient
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {U V : Signed}

def Signed.right (U : Signed) (P : Band) : Signed := ⟨U.plus*P,U.minus*P⟩

def offset (i : ℕ) : Signed := ⟨atGrid i,2⟩

theorem offset_hit (i : ℕ) : Covers (offset i) (val i - 2) :=
  ⟨_,_,grid i,numeral 2,rfl⟩

theorem Covers.right (hu : Covers U x) (hp : Hit P y) : Covers (U.right P) (x*y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact ⟨_,_,ha.mul hp,hb.mul hp,(sub_mul _ _ _).symm⟩

theorem Covers.left (hu : Covers U x) (hp : Hit P y) : Covers (U.right P) (y*x) := by
  rw [mul_comm]
  exact hu.right hp

theorem Covers.quot (hu : Covers U x) (n : ℕ) :
    Covers (U.scale 1 n) (x/n) := by
  simpa only [Nat.cast_one,mul_one_div] using hu.scale 1 n

theorem Covers.replace (hu : Covers U x) (he : x = y) : Covers U y := he ▸ hu

theorem Covers.nonneg (hu : Covers U x) (h : 0 ≤ x) : Hit U.part x := by
  rw [← max_eq_left h]
  exact hu.part

theorem Covers.upper (hu : Covers U x) (hp : Hit P y)
    (h : U.plus.hi ≤ P.lo + U.minus.lo) : x ≤ y := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact sub_le_iff_le_add.mpr (ha.2.trans ((hp.add hb).lower h))

end Grid

end PeriodicFronts
