module
public import Solutions.GridBandPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed polynomial arithmetic via a difference of nonnegative intervals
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

structure Signed where
  plus : Band
  minus : Band

def Band.signed (P : Band) : Signed := ⟨P,0⟩

def Covers (U : Signed) (x : ℝ) :=
  ∃ u v, Hit U.plus u ∧ Hit U.minus v ∧ u-v=x

instance : Neg Signed := ⟨fun U => ⟨U.minus,U.plus⟩⟩
instance : Add Signed := ⟨fun U V => ⟨U.plus+V.plus,U.minus+V.minus⟩⟩
instance : Sub Signed := ⟨fun U V => U + -V⟩
instance : Mul Signed := ⟨fun U V =>
  ⟨U.plus*V.plus+U.minus*V.minus,U.plus*V.minus+U.minus*V.plus⟩⟩

variable {U V : Signed}

theorem Hit.signed (hp : Hit P x) : Covers P.signed x :=
  ⟨x,0,hp,exact_zero,sub_zero _⟩

theorem Covers.neg (hu : Covers U x) : Covers (-U) (-x) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact ⟨v,u,hb,ha,(neg_sub _ _).symm⟩

theorem Covers.add (hu : Covers U x) (hv : Covers V y) : Covers (U+V) (x+y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  obtain ⟨s,t,hc,hd,rfl⟩ := hv
  exact ⟨u+s,v+t,ha.add hc,hb.add hd,by ring⟩

theorem Covers.sub (hu : Covers U x) (hv : Covers V y) : Covers (U-V) (x-y) := by
  rw [sub_eq_add_neg x y]
  exact hu.add hv.neg

theorem Covers.mul (hu : Covers U x) (hv : Covers V y) : Covers (U*V) (x*y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  obtain ⟨s,t,hc,hd,rfl⟩ := hv
  exact ⟨u*s+v*t,u*t+v*s,(ha.mul hc).add (hb.mul hd),
    (ha.mul hd).add (hb.mul hc),by ring⟩

end Grid

end PeriodicFronts
