module
public import Solutions.RadialFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Time evolution of radial averages along actual entire trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

variable {W : Window} {A : Sample d} {G : ℝ → Shape} {H : ℕ → ST} {U : ST} {τ δ : ℝ}

/-- The divided primitive, defined also at zero. -/
def radial (f : Shape) (y : ℝ) := ∫ v in Icc (0:ℝ) 1, f.u (y*v)

theorem radial_zero (f : Shape) : radial f 0 = f.u 0 := by
  simp [radial,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]

theorem primitive_eq (f : Shape) (x : ℝ) : anchored f.u x = x * radial f x := by
  rw [anchored_scaled,radial,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

theorem double_eq (h : Readout d k M f) (hx : x ∈ openLevels) :
    anchored (anchored f.u) x = -B x * f.M x / 2 := by
  rw [h.profile hx,shapePotential]
  have hb := B_pos hx
  field_simp <;> ring

def radialRate (f : Shape) (w : ℝ → ℝ) (y : ℝ) := meanSq f w y * deriv f.u y / y

theorem fixed_rate (h : Base d w f) (hr : RegularSlope f.u) (hy : y ∈ radii) :
    radialRate f w y = 2*f.mean w 0 := by
  rw [radialRate,stationary_deriv h hr hy]
  have := hy.1
  field_simp

namespace Trajectory
variable (h : SampleLimit A W k M G) (hs : floorS d < sLow) (hw : Speed w)
include h hs hw

theorem primitive_time (hy : y ∈ radii) (t : ℝ) :
    HasDerivAt (fun τ => anchored (G τ).u y)
      (meanSq (G t) w y * deriv (G t).u y - 2*y*(G t).mean w 0) t := by
  refine mixed (F := fun τ => anchored (anchored (G τ).u))
    (D := fun τ => anchored (G τ).u) (H := fun τ => rhs (G τ) w)
    (V := fun τ x => meanSq (G τ) w x * deriv (G τ).u x - 2*x*(G τ).mean w 0)
    isOpen_Ioo ?_ ?_ ?_ ?_ ?_ hy t
  · intro τ x hx
    have hd := (((h.averaged hs hw τ).2.2 x (inc hx)).2.const_mul (-B x)).div_const 2
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall
      (fun b => double_eq (h.readout b) (levels_open (inc hx))))).congr_deriv ?_
    rw [rhs,flux_eq hw (h.valid _) (inc hx)]
    ring
  · exact fun τ x hx =>
      level_primitive_deriv (primitive_cont (h.readout τ).regular.smooth.continuousOn)
        (levels_open (inc hx))
  · exact fun τ _ hx => rhs_deriv hw (h.valid τ) (h.readout τ).regular hx
  · exact fun _ hx => (continuous_const.mul (center_cont h hw)).sub (flux_cont h hw (inc hx))
  exact ((square_cont h hw).mul ((derivative_joint h).mono fun _ hp =>
    ⟨mem_univ _,levels_open (inc hp.2)⟩)).sub
      ((continuous_const.mul continuous_snd).mul ((center_cont h hw).comp continuous_fst)).continuousOn

theorem radial_time (hy : y ∈ radii) (t : ℝ) :
    HasDerivAt (fun τ => radial (G τ) y)
      (radialRate (G t) w y - 2*(G t).mean w 0) t := by
  have hp := hy.1
  have hd := (primitive_time h hs hw hy t).div_const y
  refine (hd.congr_deriv (show _ = radialRate (G t) w y - 2*(G t).mean w 0 by
    rw [radialRate]; field_simp)).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [primitive_eq,mul_div_cancel_left₀ _ hp.ne']

end Trajectory

end Radial

end PeriodicFronts
