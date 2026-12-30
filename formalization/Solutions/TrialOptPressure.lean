module
public import Solutions.TrialLeibniz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of pressure sections, including the full spatial integral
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

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L R : E → ℝ}

theorem bounded_sections {F : E → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ levels))
    (hb : ∀ e ∈ S, ∃ C : ℝ, ∀ᶠ u in 𝓝[S] e, ∀ x ∈ levels, |F u x| ≤ C) :
    ContinuousOn (fun e => ∫ x in levels, F e x) S := by
  intro e he
  obtain ⟨C,hC⟩ := hb e he
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict levels)
    (F := F) (f := F e) (fun _ => C) ?_ ?_
    (integrableOn_const measure_Ico_lt_top.ne) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (at_section hc hu).aestronglyMeasurable measurableSet_Ico
  · filter_upwards [hC] with u hu
    exact (ae_restrict_mem measurableSet_Ico).mono fun _ hx =>
      (Real.norm_eq_abs _).trans_le (hu _ hx)
  exact (ae_restrict_mem measurableSet_Ico).mono fun _ hx => (at_index hc hx e he).tendsto

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem opt_one_cont : ContinuousOn (fun p => optValue d f w p 1) (Ioi 0) := by
  have hc : ContinuousOn (fun u : ℝ × ℝ => integrand d f w u.2 u.1) (Ioi 0 ×ˢ levels) :=
    integrand_cont hn hf hw continuous_snd.continuousOn continuous_fst.continuousOn
      (fun _ he => he.2) (fun _ he => he.1)
  refine (bounded_sections (F := fun p x => integrand d f w x p) hc ?_).congr
    (fun _ hp => opt_integral hn hf hw hp (right_mem_Icc.mpr zero_le_one))
  intro p hp
  obtain ⟨a,b,ha,_,h⟩ := bracket hf hw
  have hp' : 0 < p := hp
  refine ⟨bound d (min a (p/2)),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hp'))] with q hq
  exact fun _ hx => integrand_bound hn hf hw (lt_min ha (half_pos hp'))
    (fun _ hy => (min_le_left _ _).trans (h _ hy).1)
    ((min_le_right _ _).trans (le_of_lt hq)) hx

theorem opt_joint (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ∈ levels) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => optValue d f w (P e) (Y e)) S := by
  refine (param_primitive (I := levels) (F := fun e x => integrand d f w x (P e)) hY
    (fun _ he => ordConnected_Ico.uIcc_subset zero_level (hy _ he)) ?_).congr ?_
  · exact integrand_cont hn hf hw continuous_snd.continuousOn (lift_first hP levels)
      (fun _ he => he.2) (fun _ he => hp _ he.1)
  intro e he
  dsimp only
  rw [opt_integral hn hf hw (hp e he) (level_interval (hy e he)),integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (hy e he).1]

end TrialFlow

end PeriodicFronts
