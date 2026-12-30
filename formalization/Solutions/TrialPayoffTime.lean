module
public import Solutions.TrialSpeedJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Time derivative of the payoff for any fixed admissible graph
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

variable (Γ : Frame d a b C w G) (h : SampleLimit A W k M G)
include Γ h

theorem edge_time (hc : 0 < c) (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun u => edgeValue d (path G u) w c p) (edgeRate d (path G t) w c p) t :=
  parameter_deriv (F := fun u q => optValue d (path G u) w q 1)
    (D := fun u q => optRate d (path G u) w q 1) isOpen_univ (mem_univ _) hc hp
    (fun u _ => opt_one_cont Γ.near (Γ.valid u) Γ.speed)
    (path_optRate Γ.near h Γ.speed continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ hu => hu.2) (right_mem_Icc.mpr zero_le_one))
    (fun u _ _ hq => opt_time Γ.near h Γ.speed hq (right_mem_Icc.mpr zero_le_one) u)

theorem remainder_time (hp : 0 < p) (hy : y ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => remainder d (path G u) w y p) (restRate d (path G t) w y p) t :=
  (opt_time Γ.near h Γ.speed hp (right_mem_Icc.mpr zero_le_one) t).fun_sub
    (opt_time Γ.near h Γ.speed hp (level_interval hy) t)

variable {P : ℝ → ℝ} (hP : PressureGraph a b C P)
include hP

theorem rest_time (t : ℝ) :
    HasDerivAt (fun u => ∫ y in levels, restTerm d (path G u) w P y)
      (∫ y in levels, restSpeed d (path G t) w P y) t := by
  obtain ⟨K,hk,ht,_⟩ := exists_compact_subset isOpen_univ (mem_univ t)
  obtain ⟨U,hU⟩ := compact_majorant Γ h hk
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict levels)
    (F := fun u => restTerm d (path G u) w P) (F' := fun u => restSpeed d (path G u) w P)
    (bound := fun _ => U) (mem_interior_iff_mem_nhds.mp ht)
    (Eventually.of_forall fun u => (restTerm_int Γ hP u).1)
    (restTerm_int Γ hP t) (speed_int Γ h t hP).1 ?_
    (integrableOn_const measure_Ico_lt_top.ne) ?_).2
  · exact (ae_restrict_mem measurableSet_Ico).mono fun _ hy u hu =>
      (Real.norm_eq_abs _).trans_le (hU _ hu _ hP _ hy)
  exact (ae_restrict_mem measurableSet_Ico).mono fun _ hy u _ =>
    (remainder_time Γ h (hP.positive hy) hy u).mul_const _

theorem payoff_time (hc : c ∈ Icc a b) (t : ℝ) :
    HasDerivAt (fun u => payoff d (path G u) w c P) (payoffRate d (path G t) w c P) t :=
  ((edge_time Γ h (hP.lower.trans_le hc.1) (hP.positive zero_level) t).fun_add
    (rest_time Γ h hP t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => graph_parts Γ hP hc _)

end TrialFlow

end PeriodicFronts
