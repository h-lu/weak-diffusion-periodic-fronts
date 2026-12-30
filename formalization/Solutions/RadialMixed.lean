module
public import Solutions.RadialIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A mixed derivative obtained from the spatial derivative of the time equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

theorem time_section {S : Set ℝ} {F : ST}
    (hc : ContinuousOn (Function.uncurry F) (plane S)) (hx : x ∈ S) :
    Continuous (fun t => F t x) :=
  hc.comp_continuous (continuous_id'.prodMk continuous_const) fun _ => ⟨mem_univ _,hx⟩

/-- Only the time derivative and its spatial derivative occur among the
continuity assumptions. The conclusion supplies the opposite mixed derivative. -/
theorem mixed {S : Set ℝ} {F D H V : ST} (hs : IsOpen S)
    (ht : ∀ t, ∀ y ∈ S, HasDerivAt (fun s => F s y) (H t y) t)
    (hx : ∀ t, ∀ y ∈ S, HasDerivAt (F t) (D t y) y)
    (hh : ∀ t, ∀ y ∈ S, HasDerivAt (H t) (V t y) y)
    (hc : ∀ y ∈ S, Continuous (fun t => H t y))
    (hv : ContinuousOn (Function.uncurry V) (plane S))
    (hy : y ∈ S) (t : ℝ) :
    HasDerivAt (fun s => D s y) (V t y) t := by
  let a := t-1
  have ha : a < t := by unfold a; linarith
  have he (b : ℝ) (hb : a < b) :
      D b y = (∫ s in a..b, V s y) + D a y := by
    have hc' : ContinuousOn (Function.uncurry (fun x s => V s x)) (S ×ˢ Icc a b) :=
      hv.comp continuous_swap.continuousOn (fun _ hp => ⟨mem_univ _,hp.1⟩)
    have hi := average_deriv (F := fun x s => H s x) hs isCompact_Icc hy
      (fun x h => (hc x h).continuousOn) hc' (fun x h s _ => hh s x h)
    have hd := (hx b y hy).sub (hx a y hy)
    have hDX : HasDerivAt (fun x => ∫ s in Icc a b, H s x) (D b y - D a y) y := by
      apply hd.congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hy] with x h
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ht s x h) ((hc x h).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hb.le,← integral_Icc_eq_integral_Ioc]
    exact sub_eq_iff_eq_add.mp (hDX.unique hi)
  have hcont := time_section hv hy
  have hd := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).add_const (D a y)
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds ha).mono fun b hb => he b hb)

end Radial

end PeriodicFronts
