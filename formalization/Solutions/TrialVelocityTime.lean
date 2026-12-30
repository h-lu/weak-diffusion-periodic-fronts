module
public import Solutions.TrialLogTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed response is the actual time derivative of the trial velocity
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

theorem implicit_positive {F D : ST} {Z : ℝ → ℝ}
    (hz : Continuous Z) (hm : ∀ u, 0 < Z u) (he : ∀ u, F u (Z u) = 0)
    (hx : ∀ u, ∀ x > 0, HasDerivAt (F u) (D u x) x)
    (hc : ContinuousOn (Function.uncurry D) (plane (Ioi 0)))
    (hp : D t (Z t) ≠ 0) (ht : HasDerivAt (fun u => F u (Z t)) a t) :
    HasDerivAt Z (-a/D t (Z t)) t := by
  have hi (u : ℝ) : uIcc (Z t) (Z u) ⊆ Ioi 0 :=
    Set.ordConnected_Ioi.uIcc_subset (hm t) (hm u)
  choose C hmC hC using fun u => secant (a := Z t) (b := Z u)
    (fun x h => hx u x (hi u h))
  have hv : Tendsto (fun u => D u (C u)) (𝓝 t) (𝓝 (D t (Z t))) :=
    (hc (t,Z t) ⟨mem_univ _,hm t⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.prodMk_nhds (middle hz hmC),
        Eventually.of_forall fun u => ⟨mem_univ _,hi u (hmC u)⟩⟩)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (((hasDerivAt_iff_tendsto_slope.mp ht).neg).div
    (hv.mono_left nhdsWithin_le_nhds) hp).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (hv.eventually_ne hp).filter_mono nhdsWithin_le_nhds]
    with u hu hn
  have hne : u-t ≠ 0 := sub_ne_zero.mpr hu
  simp only [Pi.div_apply,slope_def_field,he]
  have hu' := hC u
  rw [he] at hu'
  field_simp
  linarith only [hu']

theorem velocity_time (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
    (hx : x ∈ levels) (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun u => velocity (path G u) w x p) (response (path G t) w p x) t := by
  have g := path_curve h hw
  have hy := levels_open hx
  have hm (u : ℝ) := velocity_pos (g.valid u) hw hy hp
  have hz : Continuous (fun u => velocity (path G u) w x p) :=
    continuousOn_univ.mp (g.vel (L := id) continuousOn_id continuousOn_const continuousOn_const
      (fun _ _ => hy) (fun _ _ => hp))
  have he (u : ℝ) : logResidual (path G u) w (p*B x) (velocity (path G u) w x p) = 0 := by
    rw [logResidual,mean_velocity (g.valid _) hw hy hp,sub_self,zero_mul]
  have hs : trialSlope (path G t) w (velocity (path G t) w x p) ≠ 0 := by
    rw [trialSlope,velocity_norm (g.valid _) hw]
    exact neg_ne_zero.mpr (norm_pos (g.valid _) hw hy hp).ne'
  refine (implicit_positive (F := fun u => logResidual (path G u) w (p*B x))
    (D := fun u => trialSlope (path G u) w) hz hm he
    (fun u _ hv => logResidual_deriv (g.valid u) hw _ hv) g.trialSlope_cont hs
    (logResidual_time h hl hw (p*B x) (hm t) t)).congr_deriv ?_
  rw [trialSlope,velocity_norm (g.valid _) hw,neg_div_neg_eq,← response_eq (g.valid _) hw hx hp]
  change _ = form w (fun s => (Q (path G t) w p x s - p*B x)*signal (path G t) w s) / normSq (path G t) w p x
  simp only [Q,recip,one_mul]

end TrialFlow

end PeriodicFronts
