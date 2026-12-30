module
public import Solutions.TwinFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The endpoint trace and exact source moment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Flux

def boundary (g : ℝ → ℝ) (x : ℝ) := (1-x)*deriv g x + g x - (1-x)^2*g 0

variable (hg : Flux L g)
include hg

theorem nonneg : 0 ≤ L := (abs_nonneg _).trans (hg.first 0 zero_level)

theorem origin : |g 0| ≤ L := by simpa [B] using hg.value _ zero_level

theorem bound (hx : x ∈ levels) : |B x*restore g x| ≤ 3*L := by
  rw [restore,mul_add,show B x*(2*g 0) = 2*(B x*g 0) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hg.second x hx,Mix.abs_unit_mul (Mix.abs_B (levels_open hx)) hg.origin]

theorem reg : Mix.Smooth (restore g) :=
  (Mix.diff_smooth (Mix.diff_smooth hg.smooth)).add contDiffOn_const

theorem integrable : IntegrableOn (fun x => (1-x)*restore g x) levels := by
  refine Green.integrable_by_square (C := 3*L)
    ((continuousOn_const.sub continuousOn_id).mul (hg.reg.continuousOn.mono levels_open))
    (fun x hx => ?_)
  have hh := hg.bound hx
  rw [abs_mul,abs_of_pos (B_pos (levels_open hx))] at hh
  rw [abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
  exact ((mul_le_mul_of_nonneg_right (Green.B_lower hx) (abs_nonneg _)).trans hh).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) hg.nonneg)
      ((Green.size_one hx).trans (Green.size_le_square hx)))

theorem zero_boundary : boundary g 0 = 0 := by
  rw [boundary,Mix.even_deriv hg.smooth (fun x hx => hg.even x (levels_open hx))]
  ring

theorem dboundary (hx : x ∈ levels) : HasDerivAt (boundary g) ((1-x)*restore g x) x := by
  have hd := (hasDerivAt_id' x).const_sub 1
  refine (((hd.fun_mul (Mix.twice hg.smooth (levels_open hx))).fun_add
    (Mix.diff hg.smooth (levels_open hx))).fun_sub ((hd.pow 2).mul_const (g 0))).congr_deriv ?_
  simp only [restore]
  ring

theorem at_end : Tendsto (boundary g) (𝓝[<] 1) (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1))).const_sub 1
  have hb : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    have hh : Tendsto B (𝓝[<] 1) (𝓝 (B 1)) := B_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    simpa only [B,one_pow,sub_self] using hh
  have hv : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using hb.const_mul L : Tendsto (fun x => L*B x) (𝓝[<] 1) (𝓝 0))
    filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    rw [Real.dist_eq,sub_zero]
    exact hg.value _ hx
  have hu : Tendsto (fun x => (1-x)*deriv g x) (𝓝[<] 1) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using hl.mul_const L : Tendsto (fun x => (1-x)*L) (𝓝[<] 1) (𝓝 0))
    filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
    exact mul_le_mul_of_nonneg_left (hg.first x hx) (sub_nonneg.mpr hx.2.le)
  unfold boundary
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,sub_zero] using
    (hu.add hv).sub ((hl.pow 2).mul_const (g 0))

theorem centered : Centered (restore g) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ico_of_le (show (0:ℝ) ≤ 1 by norm_num)).mpr
    hg.integrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx => hg.dboundary (Ioo_subset_Ico_self hx)) hi
    ((hg.dboundary zero_level).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hg.at_end
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
    hg.zero_boundary,sub_zero] at he
  exact ⟨hg.integrable,he⟩

end Flux

end Twin

end PeriodicFronts
