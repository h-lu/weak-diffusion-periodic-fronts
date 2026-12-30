module
public import Solutions.MixCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The nonzero derivative of the cutoff is paid for by the point estimate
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

theorem smooth_point (ha : 0 ≤ α) (he : 0 < e) (hx : x ∈ levels) (g : ℝ → ℝ) :
    wt α x*(B x*H e g x) ≤ levelSup α g x + e := by
  have hb := B_pos (levels_open hx)
  have hp := wt_pos α hx
  have hh := mul_le_mul_of_nonneg_left (soft_upper he (g x)) (mul_pos hp hb).le
  have hu := mul_le_mul_of_nonneg_right (mul_le_one₀ (wt_le ha hx) hb.le (B_le_one x)) he.le
  change wt α x*(B x*soft e (g x)) ≤ wt α x*|B x*g x| + e
  rw [abs_mul,abs_of_pos hb]
  linarith only [hh,hu]

variable (F : Flow α k K l r)

theorem edge_bound (he : 0 < e) (ht : t ∈ F.regular) (hb : b ∈ levels) :
    -deriv (test α b) b * smoothed F e t b ≤
      2*K*(levelSup α (F.g t) b+e) := by
  have hi := levels_open hb
  have hf := F.coeff ht
  have hp := F.pos.trans_le (hf.lower _ hi)
  have hu : α*(1+b)*F.a t b ≤ 2*K := by
    have hh : 1+b ≤ 2 := by linarith only [hb.2]
    have hz : 0 ≤ 1+b := by linarith only [hb.1]
    have hv := mul_le_mul_of_nonneg_right F.exponent.2.le hz
    exact mul_le_mul (by linarith only [hh,hv]) (hf.upper _ hi) hp.le (by norm_num)
  have hv : 0 ≤ wt α b * (B b * H e (F.g t) b) :=
    (mul_pos (wt_pos α hb) (mul_pos (B_pos hi) (soft_pos he _))).le
  have hh : -deriv (test α b) b * smoothed F e t b =
      α*(1+b)*F.a t b * (wt α b*(B b*H e (F.g t) b)) := by
    rw [test_first α b hi,wt_sub α hi,smoothed,flux,Green.B_split]
    have hw := sub_pos.mpr hb.2
    field_simp
  rw [hh]
  exact mul_le_mul hu (smooth_point F.exponent.1.le he hb _) hv
    (mul_nonneg (by norm_num) F.K_pos.le)

theorem origin_bound (he : 0 < e) (ht : t ∈ F.regular) (b : ℝ) :
    deriv (test α b) 0 * smoothed F e t 0 ≤ 0 := by
  rw [test_first α b (levels_open zero_level)]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr F.exponent.1.le) (wt_pos _ zero_level).le) (flux_nonneg F he ht zero_level)

end Kato

end Mix

end PeriodicFronts
