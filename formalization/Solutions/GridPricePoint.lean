module
public import Solutions.GridPriceFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Evaluation of the quadratic trace functional including the signed correction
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
variable {Z X L M₀ : Band}

def pricePoint (Z P Q M₀ : Band) (U : Signed) (X R L S : Band) : Signed :=
  fixedPart Z P Q M₀ U X +
    ((Z*Z).signed - (R*R).signed).right (Q*M₀) +
    (M₀*M₀*(L+2*S)).signed - ((U.right 2).right M₀).right (L+S)

theorem price_point {S : Band} (hz : Hit Z z) (hp : Hit P a) (hq : Hit Q b) (hm : Hit M₀ m)
    (hu : Covers U k) (hx : Hit X (distance z))
    (hr : Hit R y) (hl : Hit L (distance y)) (hs : Hit S (TraceCost.tailLog z y)) :
    Covers (pricePoint Z P Q M₀ U X R L S) (MeanTrace.price z a b m k y) := by
  have h₀ := fixed_part hz hp hq hm hu hx
  have h₁ := (hz.sq.signed.sub hr.sq.signed).left (hq.mul hm)
  have h₂ := (hm.sq.mul (hl.add ((numeral 2).mul hs))).signed
  have h₃ := ((hu.left (numeral 2)).right hm).right (hl.add hs)
  exact ((h₀.add h₁).add h₂).sub h₃

def Profile.price (F : Profile) (i n j : ℕ) : Signed :=
  pricePoint (atGrid i) (atGrid F.low+atGrid F.cubic) (atGrid F.cubic) (F.total i)
    (offset n) (dist i) (atGrid j) (dist j) (tail i j)

theorem Profile.price_hit (F : Profile) (hi : i < base) (hj : j ≤ i) (n : ℕ) :
    Covers (F.price i n j) (MeanTrace.price (val i) F.weight.a F.weight.b
      (F.weight.total (val i)) (val n-2) (val j)) :=
  price_point (grid i) ((grid F.low).add (grid F.cubic)) (grid F.cubic) (F.total_hit i)
    (offset_hit n) (dist_hit hi) (grid j) (dist_hit (hj.trans_lt hi)) (tail_hit hj)

end Grid

end PeriodicFronts
