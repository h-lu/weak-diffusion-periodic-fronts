module
public import Solutions.Comparison
public import Solutions.Excursions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The moving scale of a centred front in physical coordinates

The observation at the centre equals four times the mass to its left.
Its derivative is the field amplitude plus the positive viscous term.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε t x R₀ : ℝ} {Y : ℝ → D d} {E : ℝ → ℝ} {u : ST}

def centredMass (Y : ℝ → D d) (u : ST) (t : ℝ) :=
  observe (Y t) + 4 * anchored (u t) d

theorem anchored_le {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ z, f z ∈ Icc (0:ℝ) 1) (x : ℝ) : |anchored f x| ≤ |x| := by
  have he := slope_bound (anchored_deriv hf) (C := 1)
    (fun y => (abs_of_nonneg (h y).1).le.trans (h y).2) 0 x
  simpa only [show anchored f 0 = 0 from intervalIntegral.integral_same, sub_zero, one_mul] using he

namespace HasProfile

theorem anchored_nonneg (hu : HasProfile ε Y u) (ht : 0 < t) (x : ℝ) :
    -(observe (Y t)/4) ≤ anchored (u t) x := by
  have hm : Monotone (anchored (u t)) := monotone_of_deriv_nonneg
    (fun z => (anchored_deriv (hu.profile.space ht) z).differentiableAt) (fun z => by
      rw [(anchored_deriv (hu.profile.space ht) z).deriv]; exact (hu.range t ht z).1)
  exact le_of_tendsto (hu.anchored_left ht) ((eventually_le_atBot x).mono fun _ hz => hm hz)

theorem centre_bounds (hu : HasProfile ε Y u) (ht : 0 < t) :
    0 ≤ centredMass Y u t ∧ |centredMass Y u t - observe (Y t)| ≤ 4*|d| := by
  rw [centredMass,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact ⟨by linarith [hu.anchored_nonneg ht d],mul_le_mul_of_nonneg_left
    (anchored_le (hu.profile.space ht) (hu.range t ht) d) (by norm_num)⟩

theorem centre_deriv (hu : HasProfile ε Y u) (hr : SpatialRegular u)
    (ht : 0 < t) (hh : u t d = 1/2) :
    HasDerivAt (centredMass Y u) (coeff Y t + 4*ε*spatialD u t d) t := by
  have he := ((hu.primitive_time (half_pos ht) (half_lt_self ht) d).const_mul 4).add_const
    (observe (Y (t/2)))
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [boundaryFlux, flux, hh]
    ring
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with r hr'
  have hf := hu.observation hr (half_pos ht) (le_of_lt hr')
  dsimp only [centredMass,primitive]
  linarith only [hf]

theorem centre_cont (hu : HasProfile ε Y u) : ContinuousOn (centredMass Y u) (Ioi 0) :=
  ((continuous_observe d).comp_continuousOn (hu.path.mono Ioi_subset_Ici_self)).add
    (continuousOn_const.mul (hu.anchored_cont.comp (f := fun t => (t,d))
      (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,mem_univ _⟩)))

theorem centre_tail (hu : HasProfile ε Y u) (ht : 0 < t)
    (hm : Monotone (u t)) (hx : 0 < x) :
    4 * x * u t (d-x) ≤ centredMass Y u t := by
  have hd := anchored_deriv (hu.profile.space ht)
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (anchored (u t)) (u t)
    (show d-x < d by linarith) (fun _ _ => (hd _).continuousAt.continuousWithinAt)
    (fun _ _ => hd _)
  rw [sub_sub_cancel] at hz'
  have h₁ := (le_div_iff₀ hx).mp ((hm hz.1.le).trans hz'.le)
  unfold centredMass
  linarith only [h₁,hu.anchored_nonneg ht (d-x)]

theorem centre_slope (hu : HasProfile ε Y u) (ht : 0 < t) (hm : Monotone (u t))
    (hh : u t d = 1/2) (hb : ∀ z, spatialD u t z ≤ spatialD u t d)
    (hR : 0 < R₀) (hr : centredMass Y u t ≤ R₀) :
    1 / (4*R₀) ≤ spatialD u t d := by
  have ha : u t (d-R₀) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [(hu.centre_tail ht hm hR).trans hr]
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope (u t) (spatialD u t)
    (show d-R₀ < d by linarith) (hu.profile.space ht).continuousOn (fun _ _ => hu.dx _ ht _)
  rw [sub_sub_cancel] at hz
  refine le_trans ?_ (hb z)
  rw [hz,hh]
  field_simp
  linarith only [ha]

end HasProfile

/-- Spatial information needed for the tail bound, independent of the field equation. -/
structure Centred (d : ℝ) (u : ST) : Prop where
  symm : ∀ t, 0 < t → ∀ z, u t (d-z) = 1-u t (d+z)
  inc : ∀ t, 0 < t → StrictMono (u t)
  max : ∀ t, 0 < t → ∀ z, spatialD u t z ≤ spatialD u t d

theorem Centred.half (h : Centred d u) (ht : 0 < t) : u t d = 1/2 := by
  have hh := h.symm _ ht 0
  rw [sub_zero,add_zero] at hh
  linarith

theorem Plan.Prescribed.centred (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] (fun z => ref (z-d))) : Centred d (scalarN ε Y) := by
  obtain ⟨h₁,h₂⟩ := h.ref_traces hε hi
  have hs := fun {s : ℝ} (hr : 0 < s) =>
    (h.equation hε).symmetric hε (continuousOn_const.mul h.field_cont) h₁ hr
  refine ⟨fun _ ht => hs ht,fun _ ht => strictMono_of_deriv_pos (h.slope_pos hε h₂ ht),?_⟩
  intro t ht z
  have hh := h.slope_order hε hi ht (x := 0) (y := |z-d|) (by simp)
  have hv := slope_symmetric (fun x => ((h.regular hε).dx _ ht x).differentiableAt) (hs ht)
  rw [add_zero] at hh
  rcases le_total d z with hz|hz
  · rwa [abs_of_nonneg (sub_nonneg.mpr hz),add_sub_cancel] at hh
  rw [abs_of_nonpos (sub_nonpos.mpr hz),← sub_eq_add_neg] at hh
  unfold spatialD at hh
  rwa [hv,add_sub_cancel] at hh

end PeriodicFronts
