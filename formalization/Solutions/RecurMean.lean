module
public import Solutions.RecurRoots
public import Solutions.EntropyGoal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Observation averages and recovered pressures in the trajectory limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {P : ℕ → ℝ → Shape}

namespace Converges
variable (h : Converges d k M P G) (hw : Speed w)
include h


theorem at_shift (t : ℝ) (hs : s ∈ band) :
    Tendsto (fun i => (P i t).r s) atTop (𝓝 ((G t).r s)) :=
  (continuous_fst.tendsto _).comp (h.at_band t hs)

theorem at_level (t : ℝ) (hs : s ∈ band) :
    Tendsto (fun i => (P i t).z s) atTop (𝓝 ((G t).z s)) :=
  (continuous_snd.tendsto _).comp (h.at_band t hs)

theorem at_low (t : ℝ) (hy : y ∈ levels) :
    Tendsto (fun i => low (P i t) y) atTop (𝓝 (low (G t) y)) :=
  ((h.smooth.values.point (x := (t,y)) ⟨mem_univ _,levels_open hy⟩).add
    (h.at_shift t low_band)).div_const _

include hw

theorem weighted (t : ℝ) {F : ℕ → ℝ → ℝ} {H : ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (F i) band)
    (hb : ∀ i s, s ∈ band → |F i s| ≤ C)
    (ht : ∀ s ∈ band, Tendsto (fun i => F i s) atTop (𝓝 (H s))) :
    Tendsto (fun i => total (P i t) w (F i)) atTop (𝓝 (total (G t) w H)) := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.2.1
  have hk := ((h.read t).read _ low_band).pos
  refine average (C := L*(1/k)*C) measurableSet_Icc measure_Icc_lt_top.ne
    (fun i => (((h.reads i t).valid.travel_cont hw).mul (hc i))) (fun i s hs => ?_)
    ((ae_restrict_mem measurableSet_Icc).mono (fun s hs => ?_))
  · rw [abs_mul,abs_mul,Shape.j,abs_of_pos (one_div_pos.mpr
      (B_pos (levels_open ((h.reads i t).valid.level hs))))]
    have hl := (Real.norm_eq_abs _).symm.trans_le (hL _ hs)
    exact mul_le_mul (mul_le_mul hl (one_div_le_one_div_of_le hk (((h.reads i t).read _ hs).cut))
      (one_div_pos.mpr (B_pos (levels_open ((h.reads i t).valid.level hs)))).le
      ((abs_nonneg _).trans hl)) (hb _ _ hs) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans hl) (one_div_pos.mpr hk).le)
  exact (Tendsto.const_mul _ (tendsto_const_nhds.div
    ((B_cont.tendsto _).comp (h.at_level t hs))
    (B_pos (levels_open ((h.read t).valid.level hs))).ne')).mul (ht _ hs)

theorem duration (t : ℝ) :
    Tendsto (fun i => (P i t).travel w) atTop (𝓝 ((G t).travel w)) := by
  simpa only [total,mul_one,Shape.travel] using h.weighted hw t
    (H := fun _ => 1) (F := fun _ _ => 1) (fun _ => continuousOn_const)
    (fun _ _ _ => abs_one.le) (fun _ _ => tendsto_const_nhds)

theorem pressure (t : ℝ) (hy : y ∈ levels) :
    Tendsto (fun i => press (P i t) w y) atTop (𝓝 (press (G t) w y)) := by
  refine Tendsto.const_mul _ (Tendsto.div
    (h.weighted hw t (F := fun i s => (P i t).P s y) (H := fun s => (G t).P s y)
      (C := 1/k) (fun i => (h.reads i t).valid.P_cont hy) ?_ ?_)
    (h.duration hw t) ((h.read t).valid.travel_pos hw).ne')
  · intro i s hs
    rw [Shape.P,abs_of_pos (one_div_pos.mpr (((h.reads i t).valid.frozen_at hs).1 _ hy))]
    exact one_div_le_one_div_of_le (((h.reads i t).read _ hs).pos)
      (((h.reads i t).read _ hs).slope _ hy).1
  intro s hs
  exact tendsto_const_nhds.div
    (((h.smooth.values.point (x := (t,y)) ⟨mem_univ _,levels_open hy⟩).add
      (h.at_shift t hs)).const_mul (B y)) (((h.read t).valid.frozen_at hs).1 _ hy).ne'

end Converges

end Recur

end PeriodicFronts
