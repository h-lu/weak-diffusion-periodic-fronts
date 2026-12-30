module
public import Solutions.BackArctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single bound for the charge against negative variation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def scale (f : Shape) (v : ℝ) := 37/100 * √(v/reach f)

variable (hf : f.Valid d) (hv : 0 < v) (hc : Cut w c)
include hf hv

theorem scale_pos : 0 < scale f v :=
  mul_pos (by norm_num) (sqrt_pos_of_pos (div_pos hv (reach_pos hf)))

theorem scale_sq : scale f v ^ 2 = (37/100)^2 * (v/reach f) := by
  rw [scale,mul_pow,sq_sqrt (div_pos hv (reach_pos hf)).le]

include hc

theorem profile_kernel (ht : t ∈ Icc 0 c) :
    Sweep.profile f v (level t) ≤ kernel (scale f v) (inc w t) := by
  have he := inc_bounds hc ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hc.mem.2⟩
  have hp := add_pos_of_pos_of_nonneg hv (mul_nonneg ht.1 (reach_pos hf).le)
  have hh := pow_le_pow_left₀ he.1 he.2 2
  rw [mul_pow,sq_sqrt ht.1] at hh
  have hr := reach_pos hf
  refine (profile_growth hf hv ht').trans ((div_le_div_of_nonneg_right
    (show v*(1-t) ≤ v from by linarith only [mul_nonneg hv.le ht.1]) hp.le).trans ?_)
  rw [kernel,div_pow,scale_sq hf hv,div_le_div_iff₀ hp (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hr.le]

theorem early_arctan :
    early w (Sweep.profile f v) ≤ scale f v * arctan (inc w c/scale f v) := by
  have hi := early_int hc.speed (Sweep.profile_cont hf hv)
  have hu := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi
  have hj := (W_cont hc.speed).mono (Icc_subset_Icc le_rfl hc.mem.2)
  have he : ContinuousOn (fun t => kernel (scale f v) (inc w t)) (Icc 0 c) :=
    continuousOn_const.div
      (continuousOn_const.add (((continuousOn_const.sub hj).div_const _).pow 2))
      (fun t _ => by positivity)
  rw [← arctan_integral hc (scale_pos hf hv),early,
    ← intervalIntegral.integral_add_adjacent_intervals
      (on_segment hu le_rfl hc.mem.2 hc.mem.1) (on_segment hu hc.mem.1 le_rfl hc.mem.2),
    hc.minus_tail le_rfl le_rfl hc.mem.2 (fun t => Sweep.profile f v (level t)),add_zero]
  exact intervalIntegral.integral_mono_on hc.mem.1 (on_segment hu le_rfl hc.mem.2 hc.mem.1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.mem.1).mpr
      (((minus_int hc.speed).mono_set (Icc_subset_Icc le_rfl hc.mem.2)).continuousOn_mul
      he isCompact_Icc)) (fun _ ht => mul_le_mul_of_nonneg_right (profile_kernel hf hv hc ht)
        (nMinus_nonneg _ _))

end BackDecay

end PeriodicFronts
