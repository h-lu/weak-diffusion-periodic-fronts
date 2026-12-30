module
public import Solutions.TrialDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior traces at the moving crossing with the exact mass dependent constant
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

theorem Regular.pressure_at (hr : Regular f w) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (press f w) (deriv (press f w) x) x := by
  have he : press f w =ᶠ[𝓝 x] mirrorPress f w :=
    Eventually.mono (isOpen_Ioo.mem_nhds hx) (fun _ hy => (mirror_eqOn _ _ (Ioo_subset_Ico_self hy)).symm)
  rw [← mirror_grad f w hx]
  exact (Mix.diff hr.smooth (levels_open (Ioo_subset_Ico_self hx))).congr_of_eventuallyEq he

def ratio (d z : ℝ) := (1+z)/capLength d

theorem ratio_pos (hn : Near d) (hz : z ∈ levels) : 0 < ratio d z :=
  div_pos (add_pos_of_pos_of_nonneg one_pos hz.1) (cap_spec hn).1.1

theorem ratio_ge (hn : Near d) (hz : z ∈ levels) : 1 ≤ ratio d z :=
  (one_le_div (cap_spec hn).1.1).mpr ((cap_spec hn).1.2.le.trans (le_add_of_nonneg_right hz.1))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem rim_lower (hx : x ∈ Ico (f.z sLow) 1) :
    (1-x)/capLength d ≤ rim d f w x := by
  have hy := outer_mem hf hx
  have hp := press_pos hf hw hy
  have hm := W_bounds hn hf hw hp (Ico_subset_Icc_self hx)
  rw [rim,factor_eq hn hf hw hp hy,span_outside hn hf hw hp (Ico_subset_Icc_self hx)]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2.le) hm.1 hm.2.2

theorem outside_lower (hx : x ∈ Ico (f.z sLow) 1) :
    ratio d (f.z sLow)*(1-x)^2 * deriv (press f w) x ^ 2 ≤ (trial d f w).outside x := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hy := outer_mem hf hx
  have h := mul_le_mul (rim_lower hn hf hw hx) (show (1-x)*(1+f.z sLow) ≤ B x by
    rw [Green.B_split]
    exact mul_le_mul_of_nonneg_left (by linarith only [hx.1]) (sub_nonneg.mpr hy.2.le))
    (mul_nonneg (sub_nonneg.mpr hy.2.le) (add_nonneg zero_le_one (hf.level low_band).1))
    (rim_mem hn hf hw hy).1.le
  exact le_trans (le_of_eq (by rw [ratio]; ring)) h

theorem outside_nonneg (hx : x ∈ Ico (f.z sLow) 1) : 0 ≤ (trial d f w).outside x :=
  (mul_nonneg (mul_nonneg (ratio_pos hn (hf.level low_band)).le (sq_nonneg _))
    (sq_nonneg _)).trans (outside_lower hn hf hw hx)

theorem outside_square : (trial d f w).No ^ 2 =
    ∫ x in Ico (f.z sLow) 1, (trial d f w).outside x :=
  Real.sq_sqrt (setIntegral_nonneg measurableSet_Ico (fun _ hx => outside_nonneg hn hf hw hx))

omit hn hw hf in
theorem outside_seg (hx : x ∈ Ico z 1) :
    Icc z x ⊆ Ico z 1 :=
  fun _ hu => ⟨hu.1,hu.2.trans_lt hx.2⟩

variable (hr : Regular f w)
include hr

theorem outside_trace (hx : x ∈ Ico (f.z sLow) 1) :
    ratio d (f.z sLow) * (trial d f w).deviation x ^ 2 ≤
      (reach x-reach (f.z sLow))*(trial d f w).No ^ 2 := by
  have hm := (ratio_pos hn (hf.level low_band)).le
  have hi := outside_seg hx
  have he := ((outside_cont hn hf hw hr).mono hi).intervalIntegrable_of_Icc (μ := volume) hx.1
  have h := reach_trace (P := press f w) hm hx
    (fun _ hu => hr.pressure_at (outer_pos hn hf (hi hu))) ((hr.grad_out hn hf).mono hi)
    he (fun _ hu => outside_lower hn hf hw (hi hu))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [intervalIntegral.integral_of_le hx.1,← integral_Ico_eq_integral_Ioc,outside_square hn hf hw]
    apply setIntegral_mono_set (outside_int hn hf hw hr)
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hu => outside_nonneg hn hf hw hu)
    exact (Ico_subset_Ico_right hx.2.le).eventuallySubset
  rw [reach_sub hx.2 (hf.level low_band).2]
  exact div_nonneg (sub_nonneg.mpr hx.1)
    (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (hf.level low_band).2)).le

end TrialFlow

end PeriodicFronts
