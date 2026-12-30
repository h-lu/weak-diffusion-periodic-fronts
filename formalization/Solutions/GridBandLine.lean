module
public import Solutions.GridBandTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The six tests applied to the pressure kernel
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
variable {L U S A₀ A₁ A₂ A₃ A₄ : Band} {d₀ d₁ d₂ d₃ d₄ : ℝ}

def fitsLine (P Q R I J L U : Band) : Bool :=
  let a₀ := I.blend
  let a₁ := I.cross L
  let a₂ := L.blend
  let b₀ := J.blend
  let b₁ := J.cross U
  let b₂ := U.blend
  lineTest P Q (R*(I.lead J)) (R*(L.lead U))
    (a₀*b₀) (a₀*b₁+a₁*b₀) (a₀*b₂+a₁*b₁+a₂*b₀) (a₁*b₂+a₂*b₁) (a₂*b₂)

theorem fits_line {I J : Band}
    (hp : Hit P a) (hq : Hit Q b) (hr : Hit R c) (hi : Hit I s) (hj : Hit J t)
    (hl : Hit L u) (hu : Hit U v) (h : fitsLine P Q R I J L U = true) :
    ResponseLine.Fits a b c s t u v := by
  have ha := hi.cross hl
  have hb := hj.cross hu
  exact line_ok hp hq (hr.mul (hi.lead hj)) (hr.mul (hl.lead hu))
    (hi.blend.mul hj.blend) ((hi.blend.mul hb).add (ha.mul hj.blend))
    (((hi.blend.mul hu.blend).add (ha.mul hb)).add (hl.blend.mul hj.blend))
    ((ha.mul hu.blend).add (hl.blend.mul hb)) (hl.blend.mul hu.blend) h

def linearOK (P Q : Band) (rate s t z : ℕ) : Bool :=
  fitsLine P Q (atGrid rate) (atGrid s) (atGrid t)
    (atGrid (radial s z)) (atGrid (radial t z))

theorem majorant {D : MeanTrace.Weight} {rate s t z : ℕ}
    (hz : z ≤ base)
    (hp : Hit P (D.eval 0)) (hq : Hit Q (D.eval (val z)))
    (h : linearOK P Q rate s t z = true) :
    ResponseLine.Majorant D (val rate) (val s) (val t) (val z) := by
  exact ⟨nn s,nn t,_,_,nn _,nn _,radial_down s hz,radial_down t hz,
    fits_line hp hq (grid rate) (grid s) (grid t) (grid _) (grid _) h⟩

end Grid

end PeriodicFronts
