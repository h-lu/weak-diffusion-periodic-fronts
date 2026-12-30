module
public import Solutions.TrialEndpointOrder
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parameter derivatives under an oriented positive-pressure integral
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

variable {F D : ST} {I : Set ℝ}

theorem parameter_deriv (ho : IsOpen I) (ht : t ∈ I) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ u ∈ I, ContinuousOn (F u) (Ioi 0))
    (hr : ContinuousOn (Function.uncurry D) (I ×ˢ Ioi (0:ℝ)))
    (hd : ∀ u ∈ I, ∀ p > 0, HasDerivAt (fun v => F v p) (D u p) u) :
    HasDerivAt (fun u => ∫ p in a..b, F u p) (∫ p in a..b, D t p) t := by
  obtain ⟨K,hk,htk,hks⟩ := exists_compact_subset ho ht
  have hi := pos_interval ha hb
  obtain ⟨C,hC⟩ := (hk.prod isCompact_uIcc).exists_bound_of_continuousOn
    (hr.mono (Set.prod_mono hks hi))
  have hm {u : ℝ} (hu : u ∈ I) := ((hc u hu).mono hi).intervalIntegrable (μ := volume)
  have hj := ((at_section hr ht).mono hi).intervalIntegrable (μ := volume)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp htk)
    ?_ (hm ht) (intervalIntegrable_iff.mp hj).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [ho.mem_nhds ht] with u hu
    exact (intervalIntegrable_iff.mp (hm hu)).aestronglyMeasurable
  · exact Eventually.of_forall fun p hp u hu => hC (u,p) ⟨hu,uIoc_subset_uIcc hp⟩
  exact Eventually.of_forall fun p hp u hu => hd u (hks hu) p (hi (uIoc_subset_uIcc hp))

theorem pressure_primitive {H : ℝ → ℝ} (hc : ContinuousOn H (Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) :
    HasDerivAt (fun u => ∫ p in a..u, H p) (H b) b :=
  intervalIntegral.integral_hasDerivAt_right ((hc.mono (pos_interval ha hb)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hb) (hc.continuousAt (Ioi_mem_nhds hb))

theorem integral_param_cont (hc : ContinuousOn (Function.uncurry F) (I ×ˢ Ioi (0:ℝ)))
    (ha : 0 < a) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ p in a..z.2, F z.1 p) (I ×ˢ Ioi (0:ℝ)) :=
  oriented_cont (S := I ×ˢ Ioi (0:ℝ)) (I := Ioi 0) (F := fun z => F z.1) (L := fun _ => a) (R := Prod.snd)
    continuousOn_const continuous_snd.continuousOn (fun _ hz => pos_interval ha hz.2)
    (hc.comp (s := (I ×ˢ Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) (continuous_fst.fst.prodMk continuous_snd).continuousOn fun _ hz =>
      ⟨hz.1.1,hz.2⟩)

end TrialFlow

end PeriodicFronts
