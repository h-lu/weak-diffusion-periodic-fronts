module
public import Solutions.PowerHardyFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The joint Hardy estimate for a reciprocal and a varying energy weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem divisor (hl : 1 ≤ l) (hx : x ≤ 1) : 0 < l-(l-1)*x := by
  have h := mul_le_of_le_one_right (sub_nonneg.mpr hl) hx
  linarith only [h]

theorem factor (ht : τ ∈ Icc (0:ℝ) 1) (hx : x ≤ 1) : 0 ≤ 1-τ*x :=
  sub_nonneg.mpr ((mul_le_of_le_one_right ht.1 hx).trans ht.2)

theorem sign (h : Fits l τ m a b k) (hx : x ≤ 1) : 0 ≤ potential m a b x := by
  have he := le_trans (mul_nonneg h.gain (le_max_right _ _)) (scalar h hx)
  have ht := nonneg_of_mul_nonneg_right he (divisor h.base hx)
  exact (mul_nonneg (factor h.rate hx) (sq_nonneg _)).trans (sub_nonneg.mp ht)

theorem square (ht : 0 ≤ t) (he : 0 ≤ v) (hx : x^2 ≤ t*v) (u : ℝ) :
    2*u*x ≤ t*u^2 + v := by
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,zero_mul] at hx
    have hx' := sq_eq_zero_iff.mp (hx.antisymm (sq_nonneg _))
    simpa [← ht,hx'] using he
  apply le_of_mul_le_mul_left _ ht
  linarith only [sq_nonneg (x-t*u),hx]

theorem point (h : Fits l τ m a b k) (hx : x ≤ 1)
    (he : 0 ≤ v) (hv : ((1-y)*s)^2 ≤ (1-τ*x)*v)
    (hf : (l-(l-1)*x)*u ≤ max x 0) :
    k*u ≤ potential m a b x - (1-y)*(2*tangent m a b x*s) + v := by
  have hh := le_trans (mul_le_mul_of_nonneg_left hf h.gain) (scalar h hx)
  rw [mul_left_comm k] at hh
  have hl := le_of_mul_le_mul_left hh (divisor h.base hx)
  linarith only [hl,square (factor h.rate hx) he hv (tangent m a b x)]

variable {U D E F : ℝ → ℝ}

theorem joint (h : Fits l τ m a b k) (h₁ : z < 1) (hz : U z ≤ 0)
    (hu : ∀ x ∈ Ico z 1, HasDerivAt U (D x) x)
    (hd : ContinuousOn D (Ico z 1)) (hx : ∀ x ∈ Ico z 1, U x ≤ 1)
    (hi : IntegrableOn E (Ico z 1)) (hj : IntegrableOn F (Ico z 1))
    (he : ∀ x ∈ Ico z 1, 0 ≤ E x)
    (hv : ∀ x ∈ Ico z 1, ((1-x)*D x)^2 ≤ (1-τ*U x)*E x)
    (hf : ∀ x ∈ Ico z 1, (l-(l-1)*U x)*F x ≤ max (U x) 0) :
    k*(∫ y in Ico z 1, F y) ≤ (1-z)*m^2 + ∫ y in Ico z 1, E y := by
  have hc : ContinuousOn U (Ico z 1) := fun _ ht => (hu _ ht).continuousAt.continuousWithinAt
  rw [← integral_const_mul]
  refine (bound (U := fun x => potential m a b (U x))
    (D := fun x => 2*tangent m a b (U x)*D x) h₁
    (fun x ht => (potential_rate _ _ _ _).comp x (hu _ ht))
    ((continuousOn_const.mul ((tangent_cont m a b).comp_continuousOn hc)).mul hd)
    (fun _ ht => sign h (hx _ ht)) hi (hj.const_mul k)
    (fun x ht => point h (hx _ ht) (he _ ht) (hv _ ht) (hf _ ht))).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (initial h.start hz) (sub_nonneg.mpr h₁.le)) le_rfl

end PowerHardy

end PeriodicFronts
