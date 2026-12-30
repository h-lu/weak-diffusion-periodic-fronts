module
public import Solutions.RadialContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Stationary slope and bounds on the scaled velocities
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

structure Reference (d k M : ℝ) (w : ℝ → ℝ) (f : Shape) : Prop where
  base : Base d w f
  read : Readout d k M f

def coeff (f : Shape) (w : ℝ → ℝ) (x : ℝ) := 2*f.mean w 0 / meanSq f w x
def target (f g : Shape) (x m : ℝ) := velocity g (f.u x + m)
def clearance (k M : ℝ) := shiftCap k M + M

namespace Reference
variable (h : Reference d k M w f)
include h

theorem pos : 0 < k := (h.read.read _ low_band).pos
theorem upper : 0 < M := (h.read.read _ low_band).M_pos
theorem speed : Speed w := h.base.speed
theorem valid : f.Valid d := h.base.valid
theorem cpos : 0 < f.mean w 0 := h.base.mean_pos
theorem clear : 0 < clearance k M := by
  rw [clearance]
  linarith only [shiftCap_large h.pos h.upper,h.upper]

theorem sq_pos (hx : x ∈ levels) : 0 < meanSq f w x :=
  mul_pos (sq_pos_of_pos (B_pos (levels_open hx))) (second_pos h.valid h.speed hx)

theorem coeff_pos (hx : x ∈ levels) : 0 < coeff f w x :=
  div_pos (mul_pos (by norm_num) h.cpos) (h.sq_pos hx)

theorem coeff_eq (hx : x ∈ radii) : deriv f.u x / x = coeff f w x := by
  rw [coeff,eq_div_iff (h.sq_pos (inc hx)).ne',mul_comm,← mul_div_assoc,
    stationary_deriv h.base h.read.regular hx]
  have hp := hx.1
  field_simp

theorem coeff_low (hx : x ∈ levels) : 2*f.mean w 0*k^2 ≤ coeff f w x := by
  have hu := (mean_inside h.valid h.speed hx).1
  have hv := (h.read.read _ low_band).lower hx
  have hh : meanSq f w x ≤ 1/k^2 :=
    (sub_pos.mp hu).le.trans (weak_sq h.pos hv)
  rw [coeff,le_div_iff₀ (h.sq_pos hx),mul_assoc]
  exact mul_le_of_le_one_right (mul_pos (by norm_num) h.cpos).le
    ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (sq_pos_of_pos h.pos).ne'))

theorem low_second (hx : x ∈ levels) :
    f.second w x * (B x * f.vel sLow x)^2 ≤ 1 := by
  have he := (sub_pos.mp (mean_inside h.valid h.speed hx).1).le
  have hh := (le_div_iff₀ (sq_pos_of_pos (h.valid.vel_pos low_band hx))).mp he
  rw [meanSq] at hh
  linarith only [hh]

theorem high_second (hx : x ∈ levels) :
    1 ≤ f.second w x * M^2 := by
  have he := (sub_pos.mp (mean_inside h.valid h.speed hx).2).le
  have hh := (div_le_iff₀ (sq_pos_of_pos (h.valid.vel_pos high_band hx))).mp he
  rw [meanSq] at hh
  have hv := (h.read.read _ high_band).slope _ hx
  have hv' : B x * f.vel sHigh x ∈ Icc k M := hv
  have hu := pow_le_pow_left₀ (h.pos.le.trans hv'.1) hv'.2 2
  linarith only [hh,mul_le_mul_of_nonneg_left hu (second_pos h.valid h.speed hx).le]

theorem target_range (hg : Readout d k M g) (hm : |m| ≤ shiftCap k M)
    (hs : s ∈ band) (ht : t ∈ band) :
    |target f g x m s - f.vel t x| ≤ clearance k M := by
  have hr := (hg.read _ hs).radius
  have hr' := (h.read.read _ ht).radius
  rw [target,velocity,Shape.vel,clearance,abs_le]
  constructor <;> linarith only [hr.1,hr.2,hr'.1,hr'.2,(abs_le.mp hm).1,(abs_le.mp hm).2]

end Reference

end Radial

end PeriodicFronts
