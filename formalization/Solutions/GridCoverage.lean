module
public import Solutions.GridSpan35033
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Excluding all positive entropy peaks at distance at least six
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone Stationary TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}
variable {S : Slab}

theorem cover : Avoids 6000 50568 :=
  (Avoids.join
    (Avoids.join
      (Avoids.join
        (Avoids.join span6000 (Avoids.join span6134 span6284))
        (Avoids.join
          (Avoids.join span6488 span6758)
          (Avoids.join span7032 span7360)))
      (Avoids.join
        (Avoids.join span7736 (Avoids.join span8195 span8756))
        (Avoids.join
          (Avoids.join span9422 span10194)
          (Avoids.join span11065 span12033))))
    (Avoids.join
      (Avoids.join
        (Avoids.join span13108 (Avoids.join span14363 span15807))
        (Avoids.join
          (Avoids.join span17445 span19276)
          (Avoids.join span21294 span23545)))
      (Avoids.join
        (Avoids.join
          (Avoids.join span26062 span28833)
          (Avoids.join span31835 span35033))
        (Avoids.join
          (Avoids.join span38383 span42262)
          (Avoids.join span46402 span50249)))))

theorem bounded (h : Recur.Peak d w G) : distance ((G 0).z sLow) < 6 := by
  by_contra! he
  have ht := LongRange.bounded h
  unfold LongRange.limit at ht
  exact cover h ⟨by norm_num <;> linarith only [he],by norm_num; linarith only [ht]⟩

theorem exp_twelve : exp 12 ≤ 163000 := by
  rw [show (12:ℝ) = (↑(12:ℕ) : ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 12).trans (by norm_num)

theorem length_lower (h : Recur.Peak d w G) : 1/82000 < 1-(G 0).z sLow := by
  have hz := (h.occurs.1 0).level low_band
  have ht := (exp_le_exp.mpr (show 2*distance ((G 0).z sLow) ≤ 12 by
    linarith only [bounded h])).trans exp_twelve
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hz.2.le),
    EndGap.exponential hz]

theorem gap_lower (h : Recur.Peak d w G) : 1/16000000000 < gap d := by
  by_contra! he
  have hn := h.near
  have ht := TrialFlow.cap_exterior hn (h.occurs.1 0)
  have hh : 447/1000 ≤ scaledMass d := by
    linarith only [Observation.balance hn,Observation.ratio_bounds.1,he]
  have hc := pow_le_pow_left₀ (by norm_num) ((length_lower h).le.trans ht) 2
  have hi : scaledMass d*capLength d^2 = gap d*(1-capLength d) :=
    (TrialFlow.cap_spec hn).2
  linarith only [hi,he,mul_pos hn.1 (TrialFlow.cap_spec hn).1.1,
    mul_le_mul hh hc (by norm_num) (by linarith only [hh])]

end Grid

end PeriodicFronts
