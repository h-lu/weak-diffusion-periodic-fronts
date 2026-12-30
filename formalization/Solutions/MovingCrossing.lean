module
public import Solutions.MovingSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The moving crossing and the pressure gradient at the sampled point
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem implicit_level {F D : ST} {Z : ℝ → ℝ}
    (hz : Continuous Z) (hm : ∀ u, Z u ∈ levels) (he : ∀ u, F u (Z u) = c)
    (hx : ∀ u, ∀ x ∈ levels, HasDerivAt (F u) (D u x) x)
    (hc : ContinuousOn (Function.uncurry D) (plane levels))
    (hp : ∀ u, ∀ x ∈ levels, 0 < D u x)
    (ht : HasDerivAt (fun u => F u (Z t)) a t) :
    HasDerivAt Z (-a/D t (Z t)) t := by
  have hi (u : ℝ) := Set.ordConnected_Ico.uIcc_subset (hm t) (hm u)
  choose C hmC hC using fun u => secant (a := Z t) (b := Z u)
    (fun x h => hx u x (hi u h))
  have hv : Tendsto (fun u => D u (C u)) (𝓝 t) (𝓝 (D t (Z t))) :=
    (hc (t,Z t) ⟨mem_univ _,hm t⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.prodMk_nhds (middle hz hmC),
        Eventually.of_forall fun u => ⟨mem_univ _,hi u (hmC u)⟩⟩)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (((hasDerivAt_iff_tendsto_slope.mp ht).neg).div
    (hv.mono_left nhdsWithin_le_nhds) (hp t _ (hm t)).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp' := hp u _ (hi u (hmC u))
  have hne : u-t ≠ 0 := sub_ne_zero.mpr hu
  simp only [Pi.div_apply,slope_def_field]
  rw [he,← he u]
  field_simp
  linarith only [hC u]

theorem dual_id (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hx : x ∈ openLevels) : diffusion f w x = 2*Green.dual (f.mean w) x := by
  have hl := (B_deriv x).fun_mul (pressure_twice hw hf hr hx)
  have he := ((((hasDerivAt_id' x).const_mul 2).fun_mul (pressure_diff hw hf hr hx)).fun_sub
    ((second_deriv hw hf hr hx).fun_mul (slope_twice hr hx)))
  have eq := hl.unique (he.congr_of_eventuallyEq (f₁ := fun y => B y * deriv (f.mean w) y)
    (by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact pressure_id hw hf hr hy))
  unfold diffusion Green.dual
  linarith only [eq]

variable (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
include h hl hw

theorem crossing_time (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => (G u).z s)
      (B ((G t).z s) * deriv ((G t).mean w) ((G t).z s) /
        (G t).vel s ((G t).z s)) t := by
  let z := (G t).z s
  have hz : z ∈ levels := (h.valid _).level hs
  have ht := (primitive_time h hl hw (levels_open hz) t).fun_add
    ((shift_time h hl hw hs t).mul_const z)
  refine (implicit_level (F := fun u => shapePosition (G u).u ((G u).r s))
    (D := fun u => (G u).vel s)
    (crossing_cont h hs) (fun _ => (h.valid _).level hs)
    (fun u => ((h.readout u).read s hs).crossing)
    (fun u _ hx => shapePosition_deriv (h.readout u).regular.smooth.continuousOn _ (levels_open hx))
    ?_ (fun _ _ hx => (h.valid _).vel_pos hs hx) ht).congr_deriv ?_
  · exact ((Trajectory.slope_joint h).mono
      (show plane levels ⊆ plane openLevels from fun _ hp => ⟨hp.1,levels_open hp.2⟩)).add
      ((shift_cont h hs).comp continuous_fst).continuousOn
  change -(gradient (G t) w z + shiftRate (G t) w s * z) / (G t).vel s z =
    B z * deriv ((G t).mean w) z / (G t).vel s z
  rw [pressure_id hw (h.valid t) (h.readout t).regular (levels_open hz)]
  unfold gradient shiftRate observed z
  ring

end Moving

end PeriodicFronts
