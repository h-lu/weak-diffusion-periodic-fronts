module
public import Solutions.ResponseLineMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two directed bounds for a nonnegative quantity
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
variable {i j n o : ℕ}

structure Band where
  lo : ℕ
  hi : ℕ

def atGrid (i : ℕ) : Band := ⟨i,i⟩

def Hit (P : Band) (x : ℝ) : Prop := val P.lo ≤ x ∧ x ≤ val P.hi

def Band.le (P Q : Band) : Bool := decide (P.hi ≤ Q.lo)
def Band.lt (P Q : Band) : Bool := decide (P.hi < Q.lo)

instance : Add Band := ⟨fun P Q => ⟨P.lo + Q.lo, P.hi + Q.hi⟩⟩
instance : Mul Band := ⟨fun P Q => ⟨downMul P.lo Q.lo, upMul P.hi Q.hi⟩⟩
instance : Sub Band := ⟨fun P Q => ⟨P.lo-Q.hi, P.hi-Q.lo⟩⟩
instance : Div Band := ⟨fun P Q => ⟨downDiv P.lo Q.hi, upDiv P.hi Q.lo⟩⟩

variable {P Q : Band}

theorem grid (i : ℕ) : Hit (atGrid i) (val i) := ⟨le_rfl,le_rfl⟩

theorem Hit.le (hp : Hit P x) (hq : Hit Q y) (h : P.le Q = true) : x ≤ y :=
  hp.2.trans ((mono (of_decide_eq_true h)).trans hq.1)

theorem Hit.lt (hp : Hit P x) (hq : Hit Q y) (h : P.lt Q = true) : x < y :=
  hp.2.trans_lt ((strict (of_decide_eq_true h)).trans_le hq.1)

theorem Hit.nn (hp : Hit P x) : 0 ≤ x := (Grid.nn _).trans hp.1

theorem Hit.pos (hp : Hit P x) (h : 0 < P.lo) : 0 < x :=
  (Grid.pos h).trans_le hp.1

theorem Hit.add (hp : Hit P x) (hq : Hit Q y) : Hit (P+Q) (x+y) :=
  ⟨(Grid.add _ _).trans_le (add_le_add hp.1 hq.1),
    (add_le_add hp.2 hq.2).trans_eq (Grid.add _ _).symm⟩

theorem Hit.mul (hp : Hit P x) (hq : Hit Q y) : Hit (P*Q) (x*y) :=
  ⟨mul_low hp.1 hq.1,mul_high hq.nn hp.2 hq.2⟩

theorem Hit.div (hp : Hit P x) (hq : Hit Q y) (h : 0 < Q.lo) : Hit (P/Q) (x/y) :=
  ⟨div_low (hq.pos h) hp.1 hq.2,div_high (Grid.pos h) hp.2 hq.1⟩

end Grid

end PeriodicFronts
