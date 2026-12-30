module
public import Solutions.GridRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An endpoint estimate for squared exterior mass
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
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}
variable {D : LineTest} {width₀ : ℕ}

def massSecant (a b r l : ℝ) := b*(r+l)*(2*a+b*(r^2+l^2))

theorem mass_secant (a b r l : ℝ) :
    (a+b*r^2)^2-(a+b*l^2)^2 = (r-l)*massSecant a b r l := by
  unfold massSecant
  ring

theorem secant_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hx : x ∈ Icc l r) :
    massSecant a b x l ≤ massSecant a b r x := by
  have h₁ := hl.trans hx.1
  unfold massSecant
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hx.2 hx.1) hb)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ h₁ hx.2 2) (pow_le_pow_left₀ hl hx.1 2)) hb))
    (by positivity) (mul_nonneg hb (add_nonneg (h₁.trans hx.2) h₁))

theorem amount_ends (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hx : x ∈ Icc l r)
    (h₁ : (a+b*l^2)^2 ≤ k*l) (h₂ : (a+b*r^2)^2 ≤ k*r) :
    (a+b*x^2)^2 ≤ k*x := by
  rcases le_total (massSecant a b x l) k with he|he
  · linarith only [h₁,mass_secant a b x l,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx.1)]
  have ht := he.trans (secant_mono ha hb hl hx)
  linarith only [h₂,mass_secant a b r x,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hx.2)]

def Frame.amountAt (S : Frame) (i k : ℕ) :=
  let x := atGrid i
  let a := S.gap+S.tariff*(x*x)
  (a*a).le (atGrid k*x)

theorem Inside.amountAt (h : Inside d f S) (hn : Near d) (he : S.amountAt i j = true) :
    (Plan.gap d+JointMass.tariff f*(val i)^2)^2 ≤ val j*val i :=
  ((h.gap hn).add (h.tariff.mul (grid i).sq)).sq.le ((grid j).mul (grid i)) he

end Grid

end PeriodicFronts
