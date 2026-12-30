module
public import Solutions.PressureAverage
public import Solutions.LegIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotone pressure and the exact normalization of its variation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

/-- Carry Lebesgue integrals to the full normalized interval. -/
theorem normalize (g : ℝ → ℝ) :
    (∫ s in band, g s) = ∫ t in (0:ℝ)..1, Cubic.width * g (level t) := by
  rw [band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le band_order.le,
    leg_integral,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set Ioo_ae_eq_Ioc]
  simp only [legTimeAt,level,Cubic.width,mul_comm (sHigh-sLow)]

def bulk (f : Shape) (y t : ℝ) :=
  Cubic.width * f.j (level t) * B y * (f.P (level t) y)^2

def normal (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  f.travel w * B y * f.second w y

theorem compose_level {g : ℝ → ℝ} (h : ContinuousOn g band) :
    ContinuousOn (fun t => g (level t)) (Icc (0:ℝ) 1) :=
  h.comp (continuous_iff_continuousAt.mpr fun t =>
    (level_deriv t).continuousAt).continuousOn (fun _ ht => level_mem ht)

variable (hf : f.Valid d)
include hf

theorem bulk_pos (hy : y ∈ levels) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < bulk f y t :=
  mul_pos (mul_pos (mul_pos Cubic.width_pos (hf.j_pos (level_mem ht)))
    (B_pos (levels_open hy))) (pow_pos (hf.P_pos (level_mem ht) hy) _)

theorem bulk_cont (hy : y ∈ levels) : ContinuousOn (bulk f y) (Icc 0 1) :=
  ((continuousOn_const.mul (compose_level hf.j_cont)).mul continuousOn_const).mul
    ((compose_level (hf.P_cont hy)).pow _)

theorem drop_rate (hy : y ∈ levels) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun v => f.P (level v) y) (-bulk f y t) t := by
  have hz := hf.shift_rate (level_in ht)
  have hp := ((hf.frozen_at (level_mem (Ioo_subset_Icc_self ht))).1 y hy).ne'
  have hd := (((hz.comp t (level_deriv t)).const_add (f.u y)).const_mul (B y))
  refine ((hasDerivAt_const t (1:ℝ)).div hd hp).congr_deriv ?_
  unfold bulk Shape.P
  simp only [Function.comp_apply,div_pow]
  ring

theorem drop_total (hy : y ∈ levels) :
    (∫ t in (0:ℝ)..1, bulk f y t) = f.P sLow y - f.P sHigh y := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (compose_level (hf.P_cont hy)) (fun _ ht => drop_rate hf hy ht)
    ((bulk_cont hf hy).intervalIntegrable_of_Icc zero_le_one).neg
  rw [intervalIntegral.integral_neg,level_one,level_zero] at hh
  linarith only [hh]

variable (hw : Speed w)
include hw

theorem normal_cont : ContinuousOn (normal f w) levels :=
  (continuousOn_const.mul B_cont.continuousOn).mul (second_spatial hf hw)

theorem normal_pos (hy : y ∈ levels) : 0 < normal f w y :=
  mul_pos (mul_pos (hf.travel_pos hw) (B_pos (levels_open hy))) (second_pos hf hw hy)

theorem normal_identity (y : ℝ) :
    normal f w y = ∫ t in (0:ℝ)..1, bulk f y t * W w t := by
  rw [normal,Shape.second,show f.travel w * B y * ((∫ s in band,
      w s * f.j s * f.P s y ^ 2) / f.travel w) =
      B y * (∫ s in band, w s * f.j s * f.P s y ^ 2) by
        have ht := hf.travel_pos hw
        field_simp,normalize,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold bulk W
  ring

omit hf hw in
theorem speed_bounds (hw : Speed w) (ht : t ∈ Icc (0:ℝ) 1) :
    W w t ∈ Icc (525/1000) 1 := by
  obtain ⟨c,h⟩ := exists_cut hw
  refine ⟨h.positive.le.trans (h.minimum ht),?_⟩
  rcases le_total t c with ha|ha
  · exact (h.before (left_mem_Icc.mpr h.mem.1) ⟨ht.1,ha⟩ ht.1).trans
      ((W_ends hw).1.2.le.trans (by norm_num))
  exact (h.after ⟨ha,ht.2⟩ (right_mem_Icc.mpr h.mem.2) ht.2).trans
    ((W_ends hw).2.2.le.trans (by norm_num))

theorem normal_bounds (hy : y ∈ levels) :
    525/1000 * (f.P sLow y - f.P sHigh y) ≤ normal f w y ∧
    normal f w y ≤ f.P sLow y - f.P sHigh y := by
  rw [normal_identity hf hw,← drop_total hf hy,← intervalIntegral.integral_const_mul]
  have hi := (bulk_cont hf hy).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hj := ((bulk_cont hf hy).mul (W_cont hw)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one (hi.const_mul _) hj (fun t ht => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (speed_bounds hw ht).1 (bulk_pos hf hy ht).le
  exact intervalIntegral.integral_mono_on zero_le_one hj hi (fun t ht =>
    mul_le_of_le_one_right (bulk_pos hf hy ht).le (speed_bounds hw ht).2)

end Reset

end PeriodicFronts
