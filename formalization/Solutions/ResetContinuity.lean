module
public import Solutions.ResetKernel
public import Solutions.LevelAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the combined transition law and integrability of its rows
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open LevelTransition

theorem kernel_parameter {α : Type*} [TopologicalSpace α] {s : Set α}
    {g h : α → ℝ} (hg : ContinuousOn g s) (hh : ContinuousOn h s)
    (hl : MapsTo g s levels) :
    ContinuousOn (fun p => K (g p) (h p)) s := by
  unfold K
  exact (continuousOn_const.mul ((continuousOn_const.sub hg).inf
    (continuousOn_const.sub hh))).div (B_cont.comp_continuousOn hg)
      (fun _ hp => (B_pos (levels_open (hl hp))).ne')

variable (hf : f.Valid d)
include hf

theorem obs_joint :
    ContinuousOn (fun p : ℝ × ℝ => obs f p.2 p.1) ((Icc 0 1) ×ˢ levels) :=
  kernel_parameter ((Z_cont hf).comp continuous_fst.continuousOn (fun _ hp => hp.1))
    continuous_snd.continuousOn (fun _ hp => Z_mem hf hp.1)

omit hf in
theorem obs_basic (hz : y ∈ levels) (hx : x ∈ levels) : K y x ≤ 2 := by
  refine ((Green.decreasing hz) hx.1).trans ?_
  rw [Green.left hz hz.1,div_le_iff₀ (show 0 < 1+y by linarith only [hz.1])]
  linarith only [hz.1]

variable (hw : Speed w)
include hw

theorem joint_interior :
    ContinuousOn (fun p : ℝ × ℝ =>
      ∫ t in Icc (0:ℝ) 1, coeff f w p.1 t * obs f p.2 t) (levels ×ˢ levels) := by
  obtain ⟨c,hc⟩ := exists_cut hw
  refine continuousOn_of_dominated (bound := fun t => 4*|deriv (W w) t|)
    (fun p hp => (act_integrable hf hw hp.1 (obs_cont hf p.2)).aestronglyMeasurable) (fun p hp => ?_) (hc.deriv_int.abs.const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [coeff,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg
      (show 0 ≤ obs f p.2 t from K_nonneg (Z_mem hf ht) hp.2)]
    have hl := A_abs hf hw hp.1 ht
    have hu : obs f p.2 t ≤ 2 := obs_basic (Z_mem hf ht) hp.2
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hl (abs_nonneg _)) hu
      (K_nonneg (Z_mem hf ht) hp.2) (by positivity)).trans_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ha : ContinuousOn (fun p : ℝ × ℝ => A f w p.1 t) (levels ×ˢ levels) :=
    (A_spatial hf hw ht).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact (ha.mul continuousOn_const).mul
    ((Green.cont (Z f t)).comp continuous_snd).continuousOn

theorem Q_cont :
    ContinuousOn (Function.uncurry (Q f w)) (levels ×ˢ levels) := by
  have hu : ContinuousOn (fun p : ℝ × ℝ => U f w p.1) (levels ×ˢ levels) :=
    (U_cont hf hw).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hv : ContinuousOn (fun p : ℝ × ℝ => V f w p.1) (levels ×ˢ levels) :=
    (V_cont hf hw).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact (((continuousOn_const.mul hu).mul ((Green.cont _).comp continuous_snd).continuousOn).add
    ((continuousOn_const.mul hv).mul ((Green.cont _).comp continuous_snd).continuousOn)).add
      (joint_interior hf hw)

omit hf hw in
theorem col_of_joint {G : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry G) (levels ×ˢ levels))
    (hx : x ∈ levels) : ContinuousOn (fun y => G y x) levels := by
  have hc : ContinuousOn (fun y : ℝ => (y,x)) levels :=
    continuousOn_id.prodMk continuousOn_const
  exact h.comp hc (fun _ hy => ⟨hy,hx⟩)

omit hf hw in
theorem row_of_joint {G : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry G) (levels ×ˢ levels))
    (hy : y ∈ levels) : ContinuousOn (G y) levels := by
  have hc : ContinuousOn (fun x : ℝ => (y,x)) levels :=
    continuousOn_const.prodMk continuousOn_id
  exact h.comp hc (fun _ hx => ⟨hy,hx⟩)

theorem Q_col_cont (x : ℝ) (hx : x ∈ levels) : ContinuousOn (fun y => Q f w y x) levels :=
  col_of_joint (Q_cont hf hw) hx

theorem Q_row_cont (hy : y ∈ levels) : ContinuousOn (Q f w y) levels :=
  row_of_joint (Q_cont hf hw) hy

theorem Q_nonneg (hn : Near d) (hy : y ∈ levels) (hx : x ∈ levels) :
    0 ≤ Q f w y x :=
  (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.le)).trans (Q_common hf hw hn hy hx)

theorem Q_abs (hn : Near d) (hy : y ∈ levels) (hx : x ∈ levels) :
    ‖Q f w y x‖ ≤ 4/B (f.z sLow) := by
  have hp := B_pos (levels_open (hf.level low_band))
  rw [Real.norm_of_nonneg (Q_nonneg hf hw hn hy hx)]
  exact (Q_upper hf hw hy hx).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ hx.1))

end Reset

end PeriodicFronts
