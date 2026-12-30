module
public import Solutions.MixCutEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior dissipation and the two integrations by parts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

theorem bend_le (R : Envelope α k K) (F : Flow α k K l r) (he : 0 < e)
    (ht : t ∈ F.regular) (hb : b ∈ levels) (hx : x ∈ Icc 0 b) :
    deriv (deriv (test α b)) x * smoothed F e t x ≤
      -(4*R.γ)*(test α b x*H e (F.g t) x) := by
  have hy := level_between zero_level hb hx
  have hi := levels_open hy
  have hh : deriv (deriv (test α b)) x * smoothed F e t x =
      -((1-α)*α*((1+x)^2*F.a t x)) * (wt α x*H e (F.g t) x) := by
    rw [test_second α b hi,smoothed,flux,Green.B_split]
    have hw := sub_pos.mpr hy.2
    field_simp
  have ha := (F.coeff ht).lower x hi
  have hl : k ≤ (1+x)^2*F.a t x :=
    ha.trans (le_mul_of_one_le_left (F.pos.le.trans ha) (one_le_pow₀
      (le_add_of_nonneg_right hy.1)))
  have hd : 4*R.γ ≤ (1-α)*α*((1+x)^2*F.a t x) := by
    refine R.integral.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (sub_le_sub_left R.gap.le 1) R.low.le)
      hl F.pos.le (mul_nonneg (sub_nonneg.mpr F.exponent.2.le) F.exponent.1.le))
  have hs : 0 ≤ H e (F.g t) x := (soft_pos he _).le
  rw [hh,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul hd (mul_le_mul_of_nonneg_right (test_le α hb x) hs)
    (mul_nonneg (test_nonneg R.low.le hb hx.2) hs)
    ((mul_pos (by norm_num) R.decay).le.trans hd)

theorem segment (hb : b ∈ levels) : Icc 0 b ⊆ openLevels :=
  fun _ hx => levels_open (level_between zero_level hb hx)

theorem parts (hb : b ∈ levels) (hf : Smooth f) (hg : Smooth g) :
    (∫ x in Icc (0:ℝ) b, f x*deriv g x) =
      f b*g b-f 0*g 0-(∫ x in Icc (0:ℝ) b, deriv f x*g x) := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb.1,← intervalIntegral.integral_of_le hb.1]
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
  · exact fun _ hx => (diff hf (level_segment (levels_open hb) hx)).hasDerivWithinAt
  · exact fun _ hx => (diff hg (level_segment (levels_open hb) hx)).hasDerivWithinAt
  · exact level_integral (diff_smooth hf).continuousOn (levels_open hb)
  exact level_integral (diff_smooth hg).continuousOn (levels_open hb)

theorem flux_parts (F : Flow α k K l r) (he : 0 < e)
    (ht : t ∈ F.regular) (hb : b ∈ levels) :
    (∫ x in Icc (0:ℝ) b, test α b x*deriv (deriv (smoothed F e t)) x) ≤
      2*K*(levelSup α (F.g t) b+e) +
      ∫ x in Icc (0:ℝ) b, deriv (deriv (test α b)) x * smoothed F e t x := by
  have hg := smooth_flux F he ht
  have hf := test_smooth α b
  rw [parts hb hf (diff_smooth hg),parts hb (diff_smooth hf) hg,test_end,
    flux_zero F he ht,zero_mul,mul_zero]
  linarith only [edge_bound F he ht hb,origin_bound F he ht b]

end Kato

end Mix

end PeriodicFronts
