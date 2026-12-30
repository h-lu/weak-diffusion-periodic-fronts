module
public import Solutions.RadialReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous and differentiable averages on compact parameter intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

section Parameter
variable {X : Type} [MetricSpace X] [LocallyCompactSpace X] {S : Set X} {I : Set ℝ}
  {F : X → ℝ → ℝ}

theorem section_cont (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) {p : X} (hp : p ∈ S) :
    ContinuousOn (F p) I :=
  hc.comp (continuous_const.prodMk continuous_id').continuousOn (fun _ hi => ⟨hp,hi⟩)

theorem average_cont (hs : IsOpen S) (hi : IsCompact I)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) :
    ContinuousOn (fun p => ∫ i in I, F p i) S := by
  intro p hp
  obtain ⟨K,hk,hp',hks⟩ := exists_compact_subset hs hp
  obtain ⟨C,hC⟩ := (hk.prod hi).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono hks (Subset.refl I)))
  have hcont : ContinuousOn (fun p => ∫ i in I, F p i) K := by
    refine continuousOn_of_dominated (bound := fun _ => C)
      (fun q hq => ((section_cont hc (hks hq)).integrableOn_compact hi).1) ?_
      (integrableOn_const hi.measure_lt_top.ne) ?_
    · intro q hq
      exact (ae_restrict_mem hi.measurableSet).mono fun i hi' => hC (q,i) ⟨hq,hi'⟩
    exact (ae_restrict_mem hi.measurableSet).mono fun i hi' =>
      hc.comp (continuous_id'.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hks hq,hi'⟩)
  exact (hcont.continuousAt (mem_interior_iff_mem_nhds.mp hp')).continuousWithinAt

end Parameter

theorem average_deriv {S I : Set ℝ} {F D : ℝ → ℝ → ℝ}
    (hs : IsOpen S) (hi : IsCompact I) (hx : x ∈ S)
    (hc : ∀ y ∈ S, ContinuousOn (F y) I)
    (hd : ContinuousOn (Function.uncurry D) (S ×ˢ I))
    (he : ∀ y ∈ S, ∀ i ∈ I, HasDerivAt (fun z => F z i) (D y i) y) :
    HasDerivAt (fun y => ∫ i in I, F y i) (∫ i in I, D x i) x := by
  obtain ⟨K,hk,hx',hks⟩ := exists_compact_subset hs hx
  obtain ⟨C,hC⟩ := (hk.prod hi).exists_bound_of_continuousOn
    (hd.mono (Set.prod_mono hks (Subset.refl I)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict I)
    (F := F) (F' := D) (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hx')
    ?_ ((hc _ hx).integrableOn_compact hi)
    ((section_cont hd hx).integrableOn_compact hi).1 ?_
    (integrableOn_const hi.measure_lt_top.ne) ?_).2
  · exact (eventually_mem_set.mpr (hs.mem_nhds hx)).mono fun y hy =>
      ((hc y hy).integrableOn_compact hi).1
  · exact (ae_restrict_mem hi.measurableSet).mono fun i hi' y hy => hC (y,i) ⟨hy,hi'⟩
  exact (ae_restrict_mem hi.measurableSet).mono fun i hi' y hy => he y (hks hy) i hi'

end Radial

end PeriodicFronts
