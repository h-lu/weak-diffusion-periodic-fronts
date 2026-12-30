module
public import Solutions.ShellGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exponential lower bound on the rescaled shell up to length one
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def factor : ℝ := 548/525
theorem factor_ge : 1 ≤ factor := by norm_num [factor]
theorem factor_pos : 0 < factor := zero_lt_one.trans_le factor_ge

theorem product_lo (hx : 0 < x) :
    1 ≤ factor * exp (scale (factor*x)) * Sweep.productLo x := by
  have hf := factor_pos
  have hp := mul_pos hf hx
  have hi := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_pos hf (exp_pos _)).le)
  change 1 ≤ _ * (x/(exp (factor*x)-1))
  rw [← mul_div_assoc,le_div_iff₀ hi,one_mul]
  linarith only [difference_quotient hp.le]

theorem spatial (hx : 0 ≤ x) :
    (1-x/2) * exp (x/2+x^2/8) ≤ 1 := by
  let F := fun t : ℝ => (1-t/2) * exp (t/2+t^2/8)
  have hd (t : ℝ) : HasDerivAt F (-(t^2/8) * exp (t/2+t^2/8)) t := by
    have hl := (hasDerivAt_id' t).div_const 2
    have hr := hl.fun_add (((hasDerivAt_id' t).pow 2).div_const 8)
    refine ((hl.const_sub 1).mul hr.exp).congr_deriv ?_
    norm_num
    ring
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t _
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  simpa only [show F 0 = 1 by norm_num [F]] using
    hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem shell_lo (hx : x ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    exp (x/2+x^2/8 - scale (factor*(p*x*(2-x)*Sweep.reach f))) ≤
      factor * (p * shell f w p x) := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,shell_zero hf hw hp,mul_one_div_cancel hp.ne',mul_one]
    simpa [scale] using factor_ge
  have hv := EndGap.short_level (show x ∈ Ioc (0:ℝ) 1 from ⟨h,hx.2⟩)
  have he := (Sweep.product_bounds hf hw (levels_open hv) hp).1
  have hg := mul_pos (mul_pos hp (B_pos (levels_open hv))) (Sweep.reach_pos hf)
  have ht := (product_lo hg).trans (mul_le_mul_of_nonneg_left he
    (mul_pos factor_pos (exp_pos _)).le)
  rw [strip_B,← mul_assoc p x] at ht
  have hd := mul_le_mul_of_nonneg_left ht (exp_pos (x/2+x^2/8)).le
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  refine le_trans (b := exp (x/2+x^2/8) *
    (factor * exp (scale (factor*(p*x*(2-x)*Sweep.reach f))) * (p*x*(2-x)*velocity f w (1-x) p)))
    (by simpa only [mul_one,mul_assoc] using hd) ?_
  have hh := mul_le_mul_of_nonneg_right (spatial hx.1)
    (mul_nonneg (mul_nonneg factor_pos.le
      (mul_nonneg hp.le (shell_pos hf hw hp (EndGap.short_strip hx)).le))
      (exp_pos (scale (factor*(p*x*(2-x)*Sweep.reach f)))).le)
  rw [shell_eq _ _ _ ⟨h,(EndGap.short_strip hx).2⟩] at hh ⊢
  linarith only [hh]

end ShellBound

end PeriodicFronts
