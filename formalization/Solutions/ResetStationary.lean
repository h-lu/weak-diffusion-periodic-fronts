module
public import Solutions.ResetGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Invariance on the full Green domain and the identity for the square
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {g u v : ℝ → ℝ} {C : ℝ}
namespace Law
variable (h : Law d f w v)
include h

open Green

theorem sample_integral (hu : Domain u) :
    IntegrableOn (fun y => v y*sample f w u y) levels ∧
    (∫ y in levels, v y*sample f w u y) = ∫ x in levels, v x*dual u x := by
  have hp := weighted_product (P := Q f w) (D := cap f)
    (show MeasurableSet levels from measurableSet_Ico) h.int (Q_cont h.valid h.speed)
    (fun _ hy _ hx => ⟨h.transition.nonneg _ hy _ hx,h.transition.upper _ hy _ hx⟩)
    hu.regular.dual_cont hu.moment
  have he : EqOn (fun y => ∫ x in levels, v y*(Q f w y x * dual u x))
      (fun y => v y*sample f w u y) levels := by
    intro y hy
    dsimp only
    rw [integral_const_mul,h.sample_Q hu hy]
  have hi : IntegrableOn (fun y => ∫ x in levels, v y*(Q f w y x * dual u x)) levels :=
    hp.integral_prod_left
  refine ⟨hi.congr_fun he measurableSet_Ico,?_⟩
  rw [← setIntegral_congr_fun (show MeasurableSet levels from measurableSet_Ico) he]
  refine (integral_integral_swap hp).trans ?_
  refine setIntegral_congr_fun measurableSet_Ico ?_
  intro x hx
  dsimp only
  simp_rw [← mul_assoc,integral_mul_const]
  exact congrArg (· * dual u x) (h.inv.fixed x hx)

theorem stationary (hu : Domain u) :
    IntegrableOn (fun x => ρ f w v x * linear f w u x) levels ∧
    (∫ x in levels, ρ f w v x * linear f w u x) = 0 := by
  obtain ⟨ha,hh⟩ := h.sample_integral hu
  have hb := h.weighted hu.regular.dual_cont hu.moment
  have he : EqOn (fun x => ρ f w v x * linear f w u x)
      (fun x => v x * sample f w u x - v x * dual u x) levels :=
    fun _ hx => (h.scaled hu.regular hx).trans (mul_sub _ _ _)
  refine ⟨(ha.sub hb).congr_fun he.symm measurableSet_Ico,?_⟩
  rw [setIntegral_congr_fun (show MeasurableSet levels from measurableSet_Ico) he,
    integral_sub ha hb,hh,sub_self]

theorem jump_expansion (hu : Smooth u) (hy : y ∈ levels) :
    act f w y (jump f u y) =
      sample f w (square u) y - 2*u y*sample f w u y + u y ^ 2 := by
  have ha := observed h.valid hu.square
  have hb : ContinuousOn (fun t => 2*u y * u (Z f t)) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul (observed h.valid hu)
  have he : jump f u y = fun t =>
      square u (Z f t) - 2*u y * u (Z f t) + u y^2 := by
    ext t
    unfold jump square
    ring
  rw [he,act_add h.valid h.speed hy
    (show ContinuousOn (fun t => square u (Z f t) - 2*u y * u (Z f t)) (Icc (0:ℝ) 1)
      from ha.sub hb) continuousOn_const,
    act_sub h.valid h.speed hy ha hb,act_scale,act_const h.valid h.speed hy]
  rfl

theorem square_identity (hu : Smooth u) (hy : y ∈ levels) :
    ρ f w v y * linear f w (square u) y - 2*u y*(ρ f w v y * linear f w u y) =
      diss v u y + variation f w v u y := by
  rw [h.scaled hu.square hy,h.scaled hu hy,hu.dual_square hy,variation,h.jump_expansion hu hy,
    diss]
  ring

end Law

end Reset

end PeriodicFronts
