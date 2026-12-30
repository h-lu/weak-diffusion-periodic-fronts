module
public import Solutions.CutFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided pressure secants for scaled and unscaled velocities
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem factor_anti (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) (hpq : p ≤ q) :
    q * inverse f w b q ≤ p * inverse f w b p := by
  have hq := hp.trans_le hpq
  have hu := (solve hf hw hb hq).1
  have hv := (solve hf hw hb hp).1
  have he := (inv_anti hf hw hb).antitoneOn hp hq hpq
  have hc := recip_cont hf hb.1 hu
  have hd := recip_cont hf hb.1 hv
  have ha : avg f w (fun s => inverse f w b q * recip f b (inverse f w b q) s + 0) ≤
      avg f w (fun s => inverse f w b p * recip f b (inverse f w b p) s + 0) := by
    apply avg_le hf hw ((continuousOn_const.mul hc).add continuousOn_const)
      ((continuousOn_const.mul hd).add continuousOn_const)
    intro s hs
    simp only [Pi.add_apply,Pi.mul_apply,add_zero,recip,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (denom_pos hf hb.1 hu hs) (denom_pos hf hb.1 hv hs)]
    linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hb.1 (disp_nonneg hf hs))]
  rw [avg_affine hf hw hc,avg_affine hf hw hd,add_zero,add_zero] at ha
  change inverse f w b q * mean f w b (inverse f w b q) ≤
    inverse f w b p * mean f w b (inverse f w b p) at ha
  rwa [(solve hf hw hb hp).2,(solve hf hw hb hq).2,mul_comm _ p,mul_comm _ q] at ha

theorem inverse_secant (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) (hpq : p ≤ q) :
    inverse f w b p - inverse f w b q ≤ 1/p - 1/q := by
  let F := fun t => inverse f w b t - t⁻¹
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (invRate f w b t - -1/t^2) t := by
    exact (inv_deriv hf hw hb ht).fun_sub ((hasDerivAt_id' t).inv ht.ne')
  have hi : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hd x hx').deriv]
    exact sub_nonneg.mpr (rate_bounds hf hw hb hx').1
  rw [one_div,one_div]
  have hh := hi hp (hp.trans_le hpq) hpq
  unfold F at hh
  linarith only [hh]

theorem scaled_anti (hx : x ∈ levels) (hp : 0 < p) (hpq : p ≤ q) :
    q * velocity f w x q ≤ p * velocity f w x p := by
  rw [velocity,velocity,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (factor_anti hf hw (B_mem (levels_open hx)) hp hpq)
    (B_pos (levels_open hx)).le

theorem velocity_secant (hx : x ∈ levels) (hp : 0 < p) (hpq : p ≤ q) :
    B x * (velocity f w x p - velocity f w x q) ≤ 1/p - 1/q := by
  have hb := (B_pos (levels_open hx)).ne'
  rw [mul_sub,velocity,velocity,mul_div_cancel₀ _ hb,mul_div_cancel₀ _ hb]
  exact inverse_secant hf hw (B_mem (levels_open hx)) hp hpq

end CutCost

end PeriodicFronts
