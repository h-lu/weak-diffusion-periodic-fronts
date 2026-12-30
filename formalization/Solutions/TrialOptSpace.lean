module
public import Solutions.TrialCutSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial derivative of the optimized action equals the prescribed entropy integrand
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem opt_factor (hp : 0 < p) (hy : y ∈ levels) :
    cutWeight (optWidth d f w p y) y = (trial d f w).factor y p := by
  rw [factor_eq hn hf hw hp hy]
  rcases le_total y (f.z sLow) with he|he
  · rw [opt_inner hn hf hw hp he,span_inside hf hw hp he,div_self (sub_pos.mpr hy.2).ne']
    exact cut_left (sub_pos.mpr (hf.level low_band).2) (by rwa [sub_sub_cancel])
  have hm : y ∈ Icc (f.z sLow) 1 := ⟨he,hy.2.le⟩
  have hr := W_bounds hn hf hw hp hm
  rw [span_outside hn hf hw hp hm,opt_outer _ _ _ _ he,cut_right hr.1 (sub_le_comm.mp hr.2.1)]

theorem optWidth_cont (hp : 0 < p) :
    ContinuousOn (optWidth d f w p) (Icc (0:ℝ) 1) :=
  W_cont hn hf hw (continuousOn_const.sup continuousOn_id) continuousOn_const
    (fun _ he => project_level hf he.2) (fun _ _ => hp)

theorem opt_space (hp : 0 < p) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (optValue d f w p) (integrand d f w y p) y := by
  let L := optWidth d f w p
  let F := cutValue d f w p
  let I := Ioo (0:ℝ) 1
  have hm : MapsTo L I (Ioc 0 (capLength d)) := fun _ hx => opt_mem hn hf hw hp hx.2.le
  have h₁ := cut_space hf hw hp hy (hm hy).1
  have h₂ := moving_quotient (F := F) (S := Ioc 0 (capLength d)) (Ioo_mem_nhds hy.1 hy.2) ordConnected_Ioo
    (fun _ hv _ hl => cut_space hf hw hp hv hl.1) (cutDiff_cont hf hw hp)
    ((optWidth_cont hn hf hw hp).mono Ioo_subset_Icc_self) hm
  have hD : cutDiff f w p y (L y) = integrand d f w y p := by
    rw [cutDiff,integrand,opt_factor hn hf hw hp (Ioo_subset_Ico_self hy)]
  rw [← hD]
  refine squeeze_deriv (L := fun x => F x (L y) - F y (L y))
    (U := fun x => F x (L x) - F y (L x)) ?_ ?_ h₂
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hy.1 hy.2)] with x hx
    exact ⟨sub_le_sub (cut_maximal hn hf hw hp (Ioo_subset_Icc_self hx) (hm hy)) le_rfl,
      sub_le_sub le_rfl (cut_maximal hn hf hw hp (Ioo_subset_Icc_self hy) (hm hx))⟩
  refine (hasDerivAt_iff_tendsto_slope.mp h₁).congr' (Eventually.of_forall fun x => ?_)
  rw [slope_def_field]

end TrialFlow

end PeriodicFronts
