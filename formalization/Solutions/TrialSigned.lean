module
public import Solutions.TrialEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous dependence of a signed average with both endpoint atoms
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


variable {E : Type} [TopologicalSpace E] {S : Set E} {F : E → ℝ → ℝ} {I : Set ℝ}

theorem at_section (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) {e : E} (he : e ∈ S) :
    ContinuousOn (F e) I :=
  hc.comp (continuous_const.prodMk continuous_id').continuousOn fun _ h => ⟨he,h⟩

theorem at_index (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) (hy : y ∈ I) :
    ContinuousOn (fun e => F e y) S :=
  hc.comp (continuous_id'.prodMk continuous_const).continuousOn fun _ h => ⟨h,hy⟩

theorem lift_first {P : E → ℝ} (hp : ContinuousOn P S) (I : Set ℝ) :
    ContinuousOn (fun u : E × ℝ => P u.1) (S ×ˢ I) :=
  hp.comp continuous_fst.continuousOn fun _ h => h.1

variable [FirstCountableTopology E]

theorem weighted_cont {g : ℝ → ℝ} (hi : IsCompact I) (hg : IntegrableOn g I)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) :
    ContinuousOn (fun e => ∫ s in I, g s * F e s) S := by
  intro e he
  obtain ⟨M,hM⟩ := hi.exists_bound_of_continuousOn (at_section hc he)
  have hu := Metric.tendstoUniformlyOn_iff.mp (section_uniform hi hc he) 1 zero_lt_one
  have hm : Integrable g (volume.restrict I) := hg
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict I)
    (F := fun z s => g s * F z s) (f := fun s => g s * F e s) (fun s => ‖g s‖ * (M+1))
    ?_ ?_ (hm.norm.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u h
    exact (hg.mul_continuousOn (at_section hc h) hi).1
  · filter_upwards [hu] with u h
    filter_upwards [ae_restrict_mem hi.measurableSet] with s hs
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hx := dist_triangle (0:ℝ) (F e s) (F u s)
    rw [dist_zero_left,dist_zero_left] at hx
    exact hx.trans (add_le_add (hM _ hs) (h _ hs).le)
  filter_upwards [ae_restrict_mem hi.measurableSet] with s hs
  exact tendsto_const_nhds.mul (at_index hc hs e he)

theorem signed_cont (hw : Speed w) (hc : ContinuousOn (Function.uncurry F) (S ×ˢ band)) :
    ContinuousOn (fun e => form w (F e)) S :=
  ((continuousOn_const.mul (at_index hc low_band)).sub
    (continuousOn_const.mul (at_index hc high_band))).add
      (weighted_cont isCompact_Icc hw.2.2.2 hc)

end TrialFlow

end PeriodicFronts
