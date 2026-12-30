module
public import Solutions.TrialSaddleSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linear decay of the trial response integral across both regions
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

theorem projected_tail (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (ha : 0 < a) (hl : ∀ x ∈ levels, a ≤ press f w x)
    (hp : p ∈ Icc a b) (hy : y ∈ levels)
    (hc : 0 < C) (hr : ∀ x ∈ Icc (0:ℝ) 1, |response f w p x| ≤ C) :
    |optRate d f w p 1 - accumulated f w p (optWidth d f w p y) y| ≤
      (C + kernelBound d f w a b * C)*(1-y) := by
  have he := ha.trans_le hp.1
  have hu := right_mem_Icc.mpr (hf.level low_band).2.le
  have hk := kernelBound_pos hn hf hw ha (he.trans_le hp.2)
  rw [optRate_one hf hw he,primitive_eq hf hw he hu]
  apply partial_primitive (level_interval hy) (weighted_continuous hf hw he _)
    (weighted_continuous hf hw he _)
  · intro x hx
    have hm := cutWeight_mem (W_bounds hn hf hw he hu).1 hx.2
    rw [weighted,abs_mul,abs_of_nonneg hm.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans (hr _ hx)
  · intro x hx
    have hh := (kernel_change hn hf hw ha hl hp (project_level hf hy.2.le) hx).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) _) hk.le)
    rw [weighted,weighted,← sub_mul,abs_mul,mul_right_comm _ C]
    exact mul_le_mul hh (hr x hx) (abs_nonneg _) ((abs_nonneg _).trans hh)
  exact (mul_pos hk hc).le

theorem kernel_cont (Γ : Frame d a b C w G) (h : SampleLimit A W k M G) :
    Continuous (fun t => kernelBound d (path G t) w a b) := by
  have h₁ := (Γ.graph 0).upper
  have hi : Continuous (fun t => inverse (path G t) w 1 b) :=
    continuousOn_univ.mp ((path_curve h Γ.speed).inv (L := id) continuousOn_id
      continuousOn_const continuousOn_const (fun _ _ => right_mem_Icc.mpr zero_le_one)
      (fun _ _ => h₁))
  exact (continuous_const.div hi fun _ => (inv_one (Γ.valid _) Γ.speed h₁).ne').div_const _

end TrialFlow

end PeriodicFronts
