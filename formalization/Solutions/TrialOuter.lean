module
public import Solutions.TrialRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absolute integrability of both exterior gradient terms and the fourth response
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

def rim (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  (trial d f w).factor x (press f w x)

def diffPrim (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  (trial d f w).primitive (press f w x) 1 - (trial d f w).primitive (press f w x) x

def edgeTerm (b : Trial) (x : ℝ) :=
  b.factor x (b.h x)*(1-x)*b.deviation x*deriv b.h x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem rim_mem (hx : x ∈ levels) : rim d f w x ∈ Ioc (0:ℝ) 1 :=
  factor_bounds hn hf hw (press_pos hf hw hx) hx

theorem rim_cont : ContinuousOn (rim d f w) levels :=
  factor_cont hn hf hw continuousOn_id (press_cont hf hw) (fun _ hx => hx)
    (fun _ hx => press_pos hf hw hx)

theorem rim_bound (ha : 0 < a) (hl : ∀ x ∈ levels, a ≤ press f w x) (hx : x ∈ levels) :
    rim d f w x ≤ (1-x) / floorWidth d a := by
  rw [rim,factor_eq hn hf hw (press_pos hf hw hx) hx]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2.le) (floor_pos hn ha)
    (span_lower hn hf hw ha hl (hl x hx) hx.2.le)

theorem diffPrim_cont : ContinuousOn (diffPrim d f w) (Ico (f.z sLow) 1) := by
  have hc := (press_cont hf hw).mono (fun _ hx => outer_mem hf hx)
  have hp : ∀ y ∈ Ico (f.z sLow) 1, 0 < press f w y :=
    fun _ hx => press_pos hf hw (outer_mem hf hx)
  exact (primitive_continuous hf hw hn hc continuousOn_const hp
    (fun _ _ => right_mem_Icc.mpr (hf.level low_band).2.le)).sub
    (primitive_continuous hf hw hn hc continuousOn_id hp (fun _ hx => Ico_subset_Icc_self hx))

theorem diffPrim_bound : ∃ C, 0 < C ∧
    ∀ y ∈ Ico (f.z sLow) 1, |diffPrim d f w y| ≤ C*(1-y) := by
  obtain ⟨a,b,ha,hb,h⟩ := bracket hf hw
  obtain ⟨C,hc,hr⟩ := response_bound hf hw ha
    ((h _ zero_level).1.trans (h _ zero_level).2)
  have hk := kernelBound_pos hn hf hw ha hb
  refine ⟨C + kernelBound d f w a b * C,by positivity,fun y hy => ?_⟩
  have hp := h _ (outer_mem hf hy)
  exact primitive_tail hn hf hw ha (fun _ hx => (h _ hx).1) hp (Ico_subset_Icc_self hy)
    hc (hr _ hp)

variable (hr : Regular f w)
include hr

theorem outside_cont : ContinuousOn (trial d f w).outside (Ico (f.z sLow) 1) :=
  (((rim_cont hn hf hw).mono (fun _ hx => outer_mem hf hx)).mul B_cont.continuousOn).mul
    ((hr.grad_out hn hf).pow 2)

theorem outside_int : IntegrableOn (trial d f w).outside (Ico (f.z sLow) 1) := by
  obtain ⟨a,b,ha,_,h⟩ := bracket hf hw
  obtain ⟨C,hc,hg⟩ := hr.grad_bound hn hf
  apply bounded_int (C := 2*C^2/floorWidth d a) (outside_cont hn hf hw hr)
  intro x hx
  have hy := outer_mem hf hx
  have hm := (rim_mem hn hf hw hy).1
  have hb := B_pos (levels_open hy)
  change |rim d f w x * B x * deriv (press f w) x ^ 2| ≤ _
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1-x)/floorWidth d a)*(2*(1-x))*deriv (press f w) x ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (rim_bound hn hf hw ha (fun _ hh => (h _ hh).1) hy) (Green.B_upper hy)
        hb.le (div_nonneg (sub_nonneg.mpr hy.2.le) (floor_pos hn ha).le)) (sq_nonneg _)
    _ = 2*((1-x)*|deriv (press f w) x|)^2 / floorWidth d a := by
      rw [mul_pow (1-x),sq_abs]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hy.2.le) (abs_nonneg _)) (hg _ hx) 2)
      two_pos.le) (floor_pos hn ha).le

theorem edge_int : IntegrableOn (edgeTerm (trial d f w)) (Ico (f.z sLow) 1) := by
  obtain ⟨_,b,_,hb,h⟩ := bracket hf hw
  obtain ⟨C,hc,hg⟩ := hr.grad_bound hn hf
  have hi : Ico (f.z sLow) 1 ⊆ levels := fun _ hx => outer_mem hf hx
  refine bounded_int (C := b*C) ((((rim_cont hn hf hw).mono hi).mul
    (continuousOn_const.sub continuousOn_id)).mul
      (((press_cont hf hw).mono hi).sub continuousOn_const) |>.mul (hr.grad_out hn hf)) ?_
  intro x hx
  have hy := hi hx
  have hm := rim_mem hn hf hw hy
  have hz := hf.level low_band
  have hd := bounded_diff ⟨(press_pos hf hw hy).le,(h _ hy).2⟩
    ⟨(press_pos hf hw hz).le,(h _ hz).2⟩
  change |rim d f w x*(1-x)*(press f w x-press f w (f.z sLow))*deriv (press f w) x| ≤ _
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hm.1,abs_of_pos (sub_pos.mpr hy.2),
    mul_right_comm (rim d f w x),mul_assoc]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hm.2).trans hd) (hg _ hx)
    (mul_nonneg (sub_nonneg.mpr hy.2.le) (abs_nonneg _)) hb.le

theorem fourth_int : IntegrableOn (fun y => diffPrim d f w y * deriv (press f w) y)
    (Ico (f.z sLow) 1) := by
  obtain ⟨C,hc,h⟩ := diffPrim_bound hn hf hw
  obtain ⟨L,_,hg⟩ := hr.grad_bound hn hf
  apply bounded_int (C := C * L) ((diffPrim_cont hn hf hw).mul (hr.grad_out hn hf))
  intro y hy
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_mul_of_nonneg_right (h _ hy) (abs_nonneg _)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hg _ hy) hc.le))

end TrialFlow

end PeriodicFronts
