module
public import Solutions.GridSignedProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The part of the mean trace estimate independent of the evaluation point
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

def fixedPart (Z P Q M₀ : Band) (U : Signed) (X : Band) : Signed :=
  let V := U-M₀.signed
  (P*P*Z).signed + (V.right (2*P)).right Z + (U*U).right X +
    (((Z*Z*Z).scale 1 3).signed - ((Z.pow 5).scale 1 5).signed).right (Q*Q) +
    ((V.right (2*Q)).right (Z*Z*Z)).scale 1 3

theorem fixed_part (hz : Hit Z z) (hp : Hit P a) (hq : Hit Q b) (hm : Hit M₀ m)
    (hu : Covers U k) (hx : Hit X (distance z)) :
    Covers (fixedPart Z P Q M₀ U X)
      (a^2*z + 2*a*(k-m)*z + k^2*distance z +
        b^2*(z^3/3-z^5/5) + 2*b*(k-m)*z^3/3) := by
  have hv := hu.sub hm.signed
  have h₁ := (hp.sq.mul hz).signed
  have h₂ := (hv.left ((numeral 2).mul hp)).right hz
  have h₃ := hu.sq.right hx
  have h₄ := (((hz.cube.quot 3).signed).sub (((hz.pow 5).quot 5).signed)).left hq.sq
  have h₅ := ((hv.left ((numeral 2).mul hq)).right hz.cube).quot 3
  norm_num only [Nat.cast_ofNat] at h₄ h₅
  exact (((h₁.add h₂).add h₃).add h₄).add h₅

end Grid

end PeriodicFronts
