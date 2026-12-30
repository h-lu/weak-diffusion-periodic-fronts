module
public import Solutions.MovingForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Temporal differentiation through the two atoms and the integrable speed derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {H D : ST} (hw : Speed w)
include hw

theorem interior_time (hc : ∀ t, ContinuousOn (H t) band)
    (hd : ContinuousOn (Function.uncurry D) (plane band))
    (he : ∀ t, ∀ s ∈ band, HasDerivAt (fun u => H u s) (D t s) t) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in band, deriv w s * H u s)
      (∫ s in band, deriv w s * D t s) t := by
  have hi : IsCompact band := isCompact_Icc
  obtain ⟨K,hk,ht,hks⟩ := exists_compact_subset isOpen_univ (mem_univ t)
  obtain ⟨C,hC⟩ := (hk.prod hi).exists_bound_of_continuousOn
    (hd.mono (Set.prod_mono hks (Subset.refl band)))
  have hI (u : ℝ) := hw.2.2.2.mul_continuousOn (hc u) hi
  have hJ := hw.2.2.2.mul_continuousOn (section_cont hd (mem_univ t)) hi
  have hW : Integrable (deriv w) (volume.restrict band) := hw.2.2.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict band)
    (F := fun u s => deriv w s * H u s) (F' := fun u s => deriv w s * D u s)
    (bound := fun s => ‖deriv w s‖ * C) (mem_interior_iff_mem_nhds.mp ht)
    (Eventually.of_forall fun u => (hI u).1) (hI t) hJ.1 ?_
    (hW.norm.mul_const C) ?_).2
  · refine (ae_restrict_mem hi.measurableSet).mono fun s hs u hu => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (u,s) ⟨hu,hs⟩) (norm_nonneg _)
  exact (ae_restrict_mem hi.measurableSet).mono fun s hs u _ =>
    (he u s hs).const_mul _

theorem form_time (hc : ∀ t, ContinuousOn (H t) band)
    (hd : ContinuousOn (Function.uncurry D) (plane band))
    (he : ∀ t, ∀ s ∈ band, HasDerivAt (fun u => H u s) (D t s) t) (t : ℝ) :
    HasDerivAt (fun u => form w (H u)) (form w (D t)) t :=
  (((he t _ low_band).const_mul (w sLow)).fun_sub
    ((he t _ high_band).const_mul (w sHigh))).fun_add (interior_time hw hc hd he t)

variable (h : SampleLimit A W k M G) (hl : floorS d < sLow)
include h hl

theorem travel_time (t : ℝ) :
    HasDerivAt (fun u => (G u).travel w) (2*form w (observed (G t) w)) t := by
  have ht := (form_time hw (H := fun u => (G u).r) (D := fun u => shiftRate (G u) w)
    (fun u => (h.valid u).r_cont) (shiftRate_joint h hw)
    (fun u _ hs => shift_time h hl hw hs u) t).neg
  refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun u =>
    travel_form hw (h.valid u))).congr_deriv ?_
  have ho := section_cont (F := fun u => observed (G u) w) (observed_joint h hw) (mem_univ t)
  unfold shiftRate
  rw [form_scale,form_sub hw continuousOn_const ho,form_const hw]
  ring

end Moving

end PeriodicFronts
