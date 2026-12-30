module
public import Solutions.GridCubicTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two systems of coefficients for bounding the mass defect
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
variable {U V : Signed}

def Band.lowerPoly (P : Band) : Polynomial :=
  ⟨(frac 19 40*P).signed,(-(frac 441 5000).signed).right (P*P),
    (frac 67 10000*(P*P*P)).signed,(-(frac 9 50000).signed).right (P.pow 4)⟩

def Band.upperPoly (P : Band) : Polynomial :=
  ⟨(frac 3 5*P).signed,(-(frac 137 1000).signed).right (P*P),
    (frac 3 250*(P*P*P)).signed,(0:Band).signed⟩

theorem Hit.poly_low (hp : Hit P s) :
    Coefficients P.lowerPoly (19/40*s) (-(441/5000)*s^2) (67/10000*s^3) (-(9/50000)*s^4) := by
  have ha := ((fraction 19 40).mul hp).signed
  have hb := (fraction 441 5000).signed.neg.right hp.sq
  have hc := ((fraction 67 10000).mul hp.cube).signed
  have hk := (fraction 9 50000).signed.neg.right (hp.pow 4)
  norm_num only [Nat.cast_ofNat] at ha hb hc hk
  exact ⟨ha,hb,hc,hk⟩

theorem Hit.poly_high (hp : Hit P s) :
    Coefficients P.upperPoly (3/5*s) (-(137/1000)*s^2) (3/250*s^3) 0 := by
  have ha := ((fraction 3 5).mul hp).signed
  have hb := (fraction 137 1000).signed.neg.right hp.sq
  have hc := ((fraction 3 250).mul hp.cube).signed
  norm_num only [Nat.cast_ofNat] at ha hb hc
  exact ⟨ha,hb,hc,exact_zero.signed⟩

theorem Hit.below (hp : Hit P s) (hq : Hit Q x) :
    Covers (P.lowerPoly.integral Q) (MassDistance.below s x) := hp.poly_low.integral hq

theorem Hit.above (hp : Hit P s) (hq : Hit Q x) :
    Covers (P.upperPoly.integral Q) (MassDistance.above s x) := hp.poly_high.integral hq

theorem Hit.tailAbove (hp : Hit P s) (hi : i ≤ base) :
    Covers (P.lowerPoly.tail i) (MassDistance.tailAbove s (val i)) := hp.poly_low.tail hi

theorem Hit.tailBelow (hp : Hit P s) (hi : i ≤ base) :
    Covers (P.upperPoly.tail i) (MassDistance.tailBelow s (val i)) := hp.poly_high.tail hi

end Grid

end PeriodicFronts
