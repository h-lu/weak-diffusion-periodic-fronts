module
public import Solutions.GridCubicData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Grid bounds for exterior masses and interior defects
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

def Band.priceScale (P : Band) := frac 52191 100000*P
def Band.outerLo (P : Band) (i : ℕ) :=
  (P.upperPoly.tail i).large
    ((massLog i).signed - (P.priceScale*(atGrid i*atGrid i)).signed)

def Band.outerHi (P : Band) (i : ℕ) :=
  (P.lowerPoly.tail i).small (massLog i).signed

def Band.innerHi (P : Band) (j i : ℕ) :=
  (P.upperPoly.integral (atGrid i)).small
    (dist j+(atGrid i-atGrid j)*P.priceScale).signed

theorem Hit.priceScale (hp : Hit P s) :
    Hit P.priceScale (52191/100000*s) := by
  have h := (fraction 52191 100000).mul hp
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem Hit.outerLo (hp : Hit P s) (hi : i ≤ base) :
    Covers (P.outerLo i) (MassDistance.outerLo s (val i)) :=
  (hp.tailBelow hi).large
    ((mass_log hi).signed.sub (hp.priceScale.mul (grid i).sq).signed)

theorem Hit.outerHi (hp : Hit P s) (hi : i ≤ base) :
    Covers (P.outerHi i) (MassDistance.outerHi s (val i)) :=
  (hp.tailAbove hi).small (mass_log hi).signed

theorem Hit.innerHi (hp : Hit P s) (hi : i < base) (hj : j ≤ i) :
    Covers (P.innerHi j i) (MassDistance.innerHi s (val j) (val i)) :=
  (hp.above (grid i)).small ((dist_hit (hj.trans_lt hi)).add
    (((grid i).sub (grid j) (mono hj)).mul hp.priceScale)).signed

end Grid

end PeriodicFronts
