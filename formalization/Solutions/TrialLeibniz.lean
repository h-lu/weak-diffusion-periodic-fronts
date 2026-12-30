module
public import Solutions.TrialParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A moving upper endpoint with a fixed positive lower pressure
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

theorem moving_pressure {I : Set ℝ} {F D : ST} {P : ℝ → ℝ}
    (ho : IsOpen I) (hi : OrdConnected I) (ht : t ∈ I) (ha : 0 < a)
    (hc : ∀ u ∈ I, ContinuousOn (F u) (Ioi 0))
    (hr : ContinuousOn (Function.uncurry D) (I ×ˢ Ioi (0:ℝ)))
    (hd : ∀ u ∈ I, ∀ p > 0, HasDerivAt (fun v => F v p) (D u p) u)
    (hP : ContinuousOn P I) (hp : ∀ u ∈ I, 0 < P u) (hD : HasDerivAt P b t) :
    HasDerivAt (fun u => ∫ p in a..P u, F u p)
      ((∫ p in a..P t, D t p) + F t (P t) * b) t := by
  let H := fun u v => ∫ p in a..v, F u p
  let E := fun u v => ∫ p in a..v, D u p
  have hx := moving_quotient (F := H) (D := E) (S := Ioi (0:ℝ))
    (ho.mem_nhds ht) hi (fun _ hu _ hv => parameter_deriv ho hu ha hv hc hr hd)
    (integral_param_cont hr ha) hP (fun _ hu => hp _ hu)
  have hy := (pressure_primitive (hc t ht) ha (hp _ ht)).comp t hD
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hx.add (hasDerivAt_iff_tendsto_slope.mp hy)).congr'
    (Eventually.of_forall fun u => ?_)
  rw [slope_def_field,slope_def_field,← add_div]
  change (H u (P u) - H t (P u) + (H t (P u) - H t (P t))) / _ = _
  rw [sub_add_sub_cancel]

theorem moving_integral_cont {I : Set ℝ} {F : ST} {P : ℝ → ℝ} (ha : 0 < a)
    (hc : ContinuousOn (Function.uncurry F) (I ×ˢ Ioi (0:ℝ)))
    (hP : ContinuousOn P I) (hp : ∀ u ∈ I, 0 < P u) :
    ContinuousOn (fun u => ∫ p in a..P u, F u p) I :=
  oriented_cont (F := F) (L := fun _ => a) (R := P)
    continuousOn_const hP (fun _ hu => pos_interval ha (hp _ hu)) hc

end TrialFlow

end PeriodicFronts
