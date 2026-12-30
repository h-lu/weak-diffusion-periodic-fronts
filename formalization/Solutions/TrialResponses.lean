module
public import Solutions.TrialAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finiteness of the signed response and the first projected term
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


theorem closed_mem (hx : x ∈ Icc (0:ℝ) 1) : x ∈ Icc (-1:ℝ) 1 :=
  ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1,hx.2⟩

theorem level_interval (hx : x ∈ levels) : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem response_input (hp : 0 < p) (hx : x ∈ levels) :
    IntegrableOn (fun s => deriv w s * (((trial d f w).q p x s - p * B x) *
      (trial d f w).deviation (f.z s))) band :=
  hw.2.2.2.mul_continuousOn
    (((Q_cont hf hw (levels_open hx) hp).sub continuousOn_const).mul (signal_cont hf hw))
    isCompact_Icc

theorem response_space (hp : 0 < p) :
    ContinuousOn (response f w p) (Icc (0:ℝ) 1) :=
  response_cont hf hw continuousOn_const continuousOn_id (fun _ _ => hp)
    (fun _ hh => closed_mem hh)

theorem response_actual {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
    {P Y : E → ℝ} (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => (trial d f w).response (P e) (Y e)) S :=
  (response_cont hf hw hP hY hp (fun _ he => closed_mem (level_interval (hy _ he)))).congr
    (fun _ he => response_eq hf hw (hy _ he) (hp _ he))

theorem response_int (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun p => (trial d f w).response p x) volume a b :=
  (response_actual hf hw continuousOn_id continuousOn_const
    (fun _ he => pos_interval ha hb he) (fun _ _ => hx)).intervalIntegrable

theorem first_cont :
    ContinuousOn (fun y =>
      ∫ p in project d f w..press f w y, (trial d f w).response p y) levels := by
  refine oriented_cont (I := Ioi 0) (F := fun y p => (trial d f w).response p y)
    continuousOn_const (press_cont hf hw)
    (fun _ hy => pos_interval (project_pos hf hw) (press_pos hf hw hy)) ?_
  exact response_actual hf hw continuous_snd.continuousOn continuous_fst.continuousOn
    (fun _ h => h.2) (fun _ h => h.1)

theorem first_int :
    IntegrableOn (fun y =>
      ∫ p in project d f w..press f w y, (trial d f w).response p y) (Ico 0 (f.z sLow)) :=
  (((first_cont hf hw).mono (short_closed (hf.level low_band))).integrableOn_compact
    isCompact_Icc).mono_set Ico_subset_Icc_self

theorem response_bound (ha : 0 < a) (hb : a ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ p ∈ Icc a b, ∀ y ∈ Icc (0:ℝ) 1, |response f w p y| ≤ C := by
  have hc : ContinuousOn (fun u : ℝ × ℝ => response f w u.1 u.2)
      (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    response_cont hf hw continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ h => ha.trans_le h.1.1) (fun _ h => closed_mem h.2)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have h : 0 ≤ C := (norm_nonneg _).trans (hC (a,0)
    ⟨left_mem_Icc.mpr hb,left_mem_Icc.mpr zero_le_one⟩)
  refine ⟨C+1,by positivity,fun p hp y hy => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (p,y) ⟨hp,hy⟩).trans (le_add_of_nonneg_right zero_le_one)

end TrialFlow

end PeriodicFronts
