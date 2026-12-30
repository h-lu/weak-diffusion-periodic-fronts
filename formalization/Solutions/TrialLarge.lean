module
public import Solutions.TrialTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic growth and full range of the exterior mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


theorem mass_zero (f : Shape) (w : ℝ → ℝ) (p : ℝ) : mass f w p 0 = 0 :=
  intervalIntegral.integral_same

theorem shell_lower (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hx : x ∈ strip) :
    (2/p)/(2-x) - 4 * disp f sHigh ≤ shell f w p x := by
  have ha := (inv_bounds hf hw (B_closed (strip_reflect hx)) hp).1
  rw [strip_B] at ha
  rw [shell,strip_B,sub_le_iff_le_add]
  have hb := sub_pos.mpr hx.2
  rw [div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne']
  have hd := mul_nonneg (sq_nonneg (2-x)) (disp_pos hf).le
  rw [show 2/p = 2*(1/p) by ring]
  linarith only [ha,hd]

theorem log_mass (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hl : l ∈ strip) :
    2/p * (log 2-log (2-l)) - 4 * disp f sHigh * l ≤ mass f w p l := by
  let D := fun x : ℝ => (2/p)/(2-x) - 4*disp f sHigh
  have ha (x : ℝ) (hx : x ∈ Icc 0 l) := sub_pos.mpr (within_strip hl hx).2
  have hc : ContinuousOn D (Icc 0 l) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun _ hx => (ha _ hx).ne').sub continuousOn_const
  let H := fun x : ℝ => 2/p * (log 2 - log (2-x)) - 4*disp f sHigh*x
  have hh : ContinuousOn H (Icc 0 l) :=
    (continuousOn_const.mul (continuousOn_const.sub
      ((continuousOn_const.sub continuousOn_id).log fun _ hx => (ha _ hx).ne'))).sub
        (continuousOn_const.mul continuousOn_id)
  have he (x : ℝ) (hx : x ∈ Ioo 0 l) : HasDerivAt H (D x) x := by
    have hv := (((hasDerivAt_id' x).const_sub 2).log (ha _ (Ioo_subset_Icc_self hx)).ne')
    refine ((((hv.const_sub (log 2)).const_mul (2/p)).fun_sub
      ((hasDerivAt_id' x).const_mul (4*disp f sHigh)))).congr_deriv ?_
    unfold D
    ring
  have hi := hc.intervalIntegrable_of_Icc hl.1 (μ := volume)
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.1 hh he hi
  have hg := ((shell_cont hf hw hp).mono (within_strip hl)).intervalIntegrable_of_Icc hl.1 (μ := volume)
  have hu := intervalIntegral.integral_mono_on hl.1 hi hg (fun _ hx =>
    shell_lower hf hw hp (within_strip hl hx))
  rw [hb] at hu
  simpa only [mass,H,sub_zero,sub_self,mul_zero] using hu

theorem mass_covers (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hq : 0 < q) :
    ∃! l, l ∈ Ioo (0:ℝ) 2 ∧ mass f w p l = q := by
  have hd := disp_pos hf
  let H := p*(q+8*disp f sHigh)
  have hh : 0 < H := by unfold H; positivity
  let l := 2 - exp (-H)
  have he : exp (-H) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hl : l ∈ strip :=
    ⟨sub_nonneg.mpr (he.le.trans one_le_two),sub_lt_self _ (exp_pos _)⟩
  have hi := log_mass hf hw hp hl
  rw [show 2-l = exp (-H) from sub_sub_cancel ..,log_exp] at hi
  have hu : q ≤ mass f w p l := by
    have hv : 0 ≤ 2/p*log 2 := mul_nonneg (div_pos two_pos hp).le (log_nonneg one_le_two)
    have ha : 2/p*H = 2*(q+8*disp f sHigh) := by unfold H; field_simp
    linarith only [hi,hv,ha,hq,hd,mul_le_mul_of_nonneg_left hl.2.le hd.le]
  have hz := mass_zero f w p
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl.1
    ((mass_cont hf hw hp).mono (within_strip hl))
    (show q ∈ Icc _ _ from ⟨hz.trans_le hq.le,hu⟩)
  have hb := within_strip hl hx
  have hv := (mass_inc hf hw hp).lt_iff_lt strip_zero hb
  refine ⟨x,⟨⟨hv.mp (hz.trans_lt (hq.trans_eq he.symm)),hb.2⟩,he⟩,?_⟩
  exact fun y hy => (mass_inc hf hw hp).injOn (Ioo_subset_Ico_self hy.1) hb (hy.2.trans he.symm)

end TrialFlow

end PeriodicFronts
