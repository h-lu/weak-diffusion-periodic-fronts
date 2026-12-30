module
public import Solutions.VanishingCutoffs
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A cutoff at increasing radii and a fixed unit-integral correction
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology ContDiff
set_option autoImplicit false
variable {x : ℝ}

def centreBump : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩
def massBump : ℝ → ℝ := centreBump.normed volume
def farCut (i : ℕ) (x : ℝ) := 1 - centreBump (x/(i+1))

theorem massBump_smooth : ContDiff ℝ ∞ massBump := centreBump.contDiff_normed
theorem massBump_support : HasCompactSupport massBump := centreBump.hasCompactSupport_normed
theorem massBump_int : Integrable massBump := centreBump.integrable_normed
theorem massBump_unit : (∫ x, massBump x) = 1 := centreBump.integral_normed

theorem massBump_zero (hx : 2 ≤ |x|) : massBump x = 0 := by
  unfold massBump
  rw [ContDiffBump.normed_def,centreBump.zero_of_le_dist,zero_div]
  rwa [dist_zero_right,Real.norm_eq_abs]

theorem farCut_smooth (i : ℕ) : ContDiff ℝ ∞ (farCut i) := by
  exact contDiff_const.sub (centreBump.contDiff.comp (contDiff_id.div_const _))

theorem farCut_range (i : ℕ) (x : ℝ) : farCut i x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr centreBump.le_one,sub_le_self _ centreBump.nonneg⟩

theorem farCut_zero (i : ℕ) (hx : |x| ≤ i+1) : farCut i x = 0 := by
  unfold farCut
  rw [centreBump.one_of_mem_closedBall,sub_self]
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < (i:ℝ)+1)]
  exact div_le_one_of_le₀ hx (by positivity)

theorem farCut_one (i : ℕ) (hx : 2*(i+1) ≤ |x|) : farCut i x = 1 := by
  unfold farCut
  rw [centreBump.zero_of_le_dist,sub_zero]
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+1)]
  exact (le_div_iff₀ (by positivity)).mpr hx

theorem farCut_vanish : VanishFactor farCut := by
  refine ⟨fun i => (farCut_smooth i).continuous,fun x => ?_,1,fun i x => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with i hi
    exact (farCut_zero i (hi.trans (le_add_of_nonneg_right zero_le_one))).symm
  · rw [abs_of_nonneg (farCut_range _ _).1]
    exact (farCut_range _ _).2

theorem farCut_d (i : ℕ) : deriv (farCut i) =
    fun z => -(deriv centreBump (z/(i+1))*(1/(i+1))) := by
  funext z
  have hc : ContDiff ℝ ∞ (centreBump : ℝ → ℝ) := centreBump.contDiff
  exact ((((hc.differentiable (by simp)) _).hasDerivAt.comp z
    ((hasDerivAt_id' z).div_const (i+1))).const_sub 1).deriv

theorem farCut_dd (i : ℕ) : deriv (deriv (farCut i)) =
    fun z => -(deriv (deriv centreBump) (z/(i+1))*(1/(i+1))*(1/(i+1))) := by
  rw [farCut_d]
  funext z
  have hc := smooth_deriv (f := centreBump) centreBump.contDiff
  exact (((((hc.differentiable (by simp)) _).hasDerivAt.comp z
    ((hasDerivAt_id' z).div_const (i+1))).mul_const (1/(i+1))).fun_neg).deriv

theorem farCut_d_vanish : VanishFactor (fun i => deriv (farCut i)) := by
  have hc := smooth_deriv (f := centreBump) centreBump.contDiff
  obtain ⟨C,hC⟩ := centreBump.hasCompactSupport.deriv.exists_bound_of_continuous hc.continuous
  refine ⟨fun i => (smooth_deriv (farCut_smooth i)).continuous,fun x => ?_,C,fun i x => ?_⟩
  · simp_rw [farCut_d]
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hx : Tendsto (fun i : ℕ => x/(i+1)) atTop (𝓝 0) := by
      simpa only [mul_one_div,mul_zero] using hz.const_mul x
    simpa only [mul_zero,neg_zero,Function.comp_apply] using (((hc.continuous.tendsto _).comp hx).mul hz).neg
  rw [farCut_d,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1/((i:ℝ)+1))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity))).trans (hC _)

theorem farCut_dd_vanish : VanishFactor (fun i => deriv (deriv (farCut i))) := by
  have hc := smooth_deriv (smooth_deriv (f := centreBump) centreBump.contDiff)
  obtain ⟨C,hC⟩ := centreBump.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hc.continuous
  refine ⟨fun i => (smooth_deriv (smooth_deriv (farCut_smooth i))).continuous,
    fun x => ?_,C,fun i x => ?_⟩
  · simp_rw [farCut_dd]
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hx : Tendsto (fun i : ℕ => x/(i+1)) atTop (𝓝 0) := by
      simpa only [mul_one_div,mul_zero] using hz.const_mul x
    simpa only [mul_zero,neg_zero,Function.comp_apply] using ((((hc.continuous.tendsto _).comp hx).mul hz).mul hz).neg
  have hi : |1/((i:ℝ)+1)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  rw [farCut_dd,abs_neg,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hi).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (hC _)

end PeriodicFronts
