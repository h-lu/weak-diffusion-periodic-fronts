module
public import Solutions.TrialAccumulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the trial part up to and including the singular endpoint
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

theorem trialPart_time (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
    (hp : 0 < p) (hL : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => trialPart (path G u) w p l y)
      (accumulated (path G t) w p l y) t := by
  have g := path_curve h hw
  let F := fun u => cut (fun x => velocity (path G u) w x p) l
  let D := fun u => weighted (path G u) w p l
  have hi (u : ℝ) : IntegrableOn (F u) (Ico 0 y) :=
    (cut_trial_int (g.valid u) hw hp hL).mono_set (inside_closed hy)
  have hj : IntegrableOn (D t) (Ico 0 y) := weighted_int (g.valid _) hw hp l hy
  obtain ⟨K,hk,ht,_⟩ := exists_compact_subset isOpen_univ (mem_univ t)
  have hc : ContinuousOn (Function.uncurry D) (K ×ˢ Icc (0:ℝ) 1) :=
    path_weighted h hw (R := id) continuousOn_id continuousOn_const continuousOn_const
      (fun _ _ => hp) (fun _ _ => hL)
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hc
  rw [accumulated,intervalIntegral.integral_of_le hy.1,← integral_Ico_eq_integral_Ioc]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ico 0 y))
    (F := F) (F' := D) (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp ht)
    (Eventually.of_forall fun u => (hi u).1) (hi t) hj.1 ?_
    (integrableOn_const measure_Ico_lt_top.ne) ?_).2
  · exact (ae_restrict_mem measurableSet_Ico).mono fun x hx u hu =>
      hC (u,x) ⟨hu,level_interval (inside_closed hy hx)⟩
  exact (ae_restrict_mem measurableSet_Ico).mono fun x hx u _ =>
    (velocity_time h hl hw (inside_closed hy hx) hp u).const_mul _

end TrialFlow

end PeriodicFronts
