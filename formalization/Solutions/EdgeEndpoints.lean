module
public import Solutions.EdgeDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the comparison derivative without a pressure trace at one
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem dev_bound : ∃ b, 0 < b ∧ ∀ x ∈ levels, |dev f w x| ≤ b := by
  obtain ⟨_,b,_,hb,h⟩ := bracket hf hw
  have hz := hf.level low_band
  exact ⟨b,hb,fun x hx => bounded_diff ⟨(press_pos hf hw hx).le,(h _ hx).2⟩
    ⟨(press_pos hf hw hz).le,(h _ hz).2⟩⟩

theorem potential_right (d : ℝ) : Tendsto (potential d f w) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := dev_bound hf hw
  have he : Tendsto (fun x => |transport d x| * b^2/2) (𝓝[<] 1) (𝓝 0) := by
    have hc := ((transport_cont d).abs.mul (continuous_const (y := b^2))).div_const 2
    simpa only [Pi.mul_apply,transport,sub_self,zero_mul,abs_zero,zero_div] using
      ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  rw [Real.norm_eq_abs,potential,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2) (abs_nonneg _)) (by norm_num)

include hn

theorem current_cont (hr : Regular f w) :
    ContinuousOn (current d f w) (Ico (f.z sLow) 1) := by
  have hd : ContinuousOn (dev f w) (Ico (f.z sLow) 1) :=
    ((press_cont hf hw).sub continuousOn_const).mono (fun _ hx => outer_mem hf hx)
  exact (((transport_cont d).continuousOn.mul hd).mul (hr.grad_out hn hf)).sub
    ((continuousOn_const.mul (amplitude_cont d).continuousOn).mul (hd.pow 2))

theorem current_int (hr : Regular f w) :
    IntegrableOn (current d f w) (Ico (f.z sLow) 1) := by
  obtain ⟨b,hb,h⟩ := dev_bound hf hw
  obtain ⟨C,hc,hg⟩ := hr.grad_bound hn hf
  refine bounded_int (C := b*C+3/4*b^2) (current_cont hn hf hw hr) (fun x hx => ?_)
  have hu := amplitude_pos hn hx.2
  have hu' : amplitude d x ≤ 1 := by
    have hi := rim_interval hn hf hw hx
    nlinarith only [hi.1.trans hi.2, sq_nonneg (amplitude d x-1)]
  have hv := h x (outer_mem hf hx)
  rw [current]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [transport,abs_mul,abs_mul,abs_mul,abs_of_pos hu,abs_of_pos (sub_pos.mpr hx.2),
      mul_comm (1-x),mul_right_comm (amplitude d x), mul_assoc]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hu').trans hv) (hg x hx)
      (by exact mul_nonneg (sub_nonneg.mpr hx.2.le) (abs_nonneg _)) hb.le
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos (by norm_num : (0:ℝ)<3/4),abs_pow]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hu')
    (pow_le_pow_left₀ (abs_nonneg _) hv 2) (sq_nonneg _) (by norm_num)

end EdgeGain

end PeriodicFronts
