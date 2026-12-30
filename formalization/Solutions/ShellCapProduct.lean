module
public import Solutions.ShellPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the trial shell by the reciprocal of a squared polynomial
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem product (hx : x ∈ openLevels) (hp : 0 < p) :
    p * B x * velocity f w x p * poly (p * B x * Sweep.reach f)^2 ≤ 1 := by
  have hv := velocity_pos hf hw hx hp
  have ht := mul_pos (mul_pos hp (B_pos hx)) (Sweep.reach_pos hf)
  have he : p * B x * Sweep.reach f ≤
      Sweep.ell f (velocity f w x p) + Sweep.ell f (velocity f w x p)^2/40 := by
    have hi := Sweep.gain_quad hf hw hv
    rw [Sweep.gain,mean_velocity hf hw hx hp] at hi
    exact hi
  have hl := Sweep.ell_pos hf hv
  have hd := sub_pos.mpr (one_lt_exp_iff.mpr hl)
  rw [Sweep.product_eq hf hv,div_mul_eq_mul_div,div_le_iff₀ hd,one_mul]
  exact gain_bound hl.le ht.le he

theorem shell_product (hx : x ∈ Icc (0:ℝ) 1) (hp : 0 < p)
    (ha : 0 ≤ a) (he : a ≤ p * x * (2-x) * Sweep.reach f) :
    p * shell f w p x * ((1-x/2) * poly a ^ 2) ≤ 1 := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h] at he ⊢
    have ht : a = 0 := le_antisymm (by simpa only [mul_zero,zero_mul] using he) ha
    rw [ht,shell_zero hf hw hp,mul_one_div_cancel hp.ne',poly]
    norm_num
  have hs := EndGap.short_level (show x ∈ Ioc (0:ℝ) 1 from ⟨h,hx.2⟩)
  have hu := product hf hw (levels_open hs) hp
  have ht := mul_pos (mul_pos hp (B_pos (levels_open hs))) (velocity_pos hf hw (levels_open hs) hp)
  rw [strip_B] at hu ht
  rw [mul_assoc p x (2-x)] at he
  have hh := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (poly_pos ha).le (poly_mono ha he) 2) ht.le).trans hu
  rw [shell_eq _ _ _ ⟨h,(EndGap.short_strip hx).2⟩]
  linarith only [hh]

theorem shell_affine (hx : x ∈ Icc (0:ℝ) 1) (hp : 0 < p)
    (ha : 0 ≤ a) (he : a ≤ p*x*(2-x)*Sweep.reach f)
    (hh : 0 ≤ H) (hs : H^2 ≤ 1-x/2) (hv : 0 ≤ v) (ht : v ≤ H * poly a) :
    p * shell f w p x * v^2 ≤ 1 := by
  have hl := mul_nonneg hp.le (shell_pos hf hw hp (EndGap.short_strip hx)).le
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv ht 2) hl) ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) hl).trans
    (shell_product hf hw hx hp ha he)

end ShellBound

end PeriodicFronts
