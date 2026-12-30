module
public import Solutions.RadialLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform lower bound on the correction at a separated pair of contacts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

namespace Reference
variable (h : Reference d k M w f)
include h

theorem correction_margin (hb : b ∈ levels) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ (g : Shape) (x m : ℝ), Site d k M w f g x m → x ∈ Icc 0 b →
      (Upper g f m → η ≤ offset g f m sHigh → correction f g w x m ≤ -a) ∧
      (Upper f g (-m) → η ≤ offset f g (-m) sHigh → a ≤ correction f g w x m) := by
  obtain ⟨A,hA,ha⟩ := h.response_margin hb hη
  have hc := h.cpos
  have hk := h.pos
  have hm := h.upper
  refine ⟨(2*f.mean w 0*k^2)*A/M,by positivity,?_⟩
  intro g x m p hx
  obtain ⟨hu,hl⟩ := ha g x m p hx
  have hh {r : ℝ} (hr : A ≤ r) :
      (2*f.mean w 0*k^2)*A/M ≤ coeff f w x * r / g.travel w :=
    div_le_div₀ (mul_nonneg (h.coeff_pos p.level).le (hA.le.trans hr))
      (mul_le_mul (h.coeff_low p.level) hr hA.le (h.coeff_pos p.level).le)
      p.duration (duration_bound p.other h.speed)
  refine ⟨fun u e => ?_,fun u e => hh (hl u e)⟩
  have he := hh (le_neg.mpr (hu u e))
  rw [mul_neg,neg_div] at he
  exact le_neg.mpr he

theorem separated (hb : b ∈ levels) (hη : 0 < η) (h₁ : η ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ (g : Shape) (x y m l δ : ℝ),
      Site d k M w f g x m → Site d k M w f g y l →
      Slide k M δ g f x m → Slide k M δ f g y (-l) →
      x ∈ Icc 0 b → y ∈ Icc 0 b →
      2*η ≤ below δ g f x + below δ f g y →
      a ≤ correction f g w y l - correction f g w x m := by
  obtain ⟨A,hA,ha⟩ := h.correction_margin hb hη
  refine ⟨A,hA,?_⟩
  intro g x y m l δ p q hp hq hx hy he
  rcases hp.separate hq h₁ he with h₀|h₀
  · have hh := (ha g x m p hx).1 hp.upper h₀
    linarith only [hh,q.lower_correction hq.upper]
  have hh := (ha g y l q hy).2 hq.upper h₀
  linarith only [hh,p.upper_correction hp.upper]

end Reference

end Radial

end PeriodicFronts
