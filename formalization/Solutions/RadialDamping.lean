module
public import Solutions.RadialSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds for the secant coefficient of the squared reciprocal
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

def damping (f g : Shape) (w : ℝ → ℝ) (x m s : ℝ) :=
  2*f.mean w 0 * (B x * g.vel s x + B x * target f g x m s) /
    (f.second w x * (B x * target f g x m s)^2)

def dampingCap (k M : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  2*f.mean w 0 * (2*M + clearance k M) / ((1/M^2)*(k/2)^2)

theorem Reference.damping_pos (h : Reference d k M w f) : 0 < dampingCap k M f w := by
  have hc := h.cpos
  have hk := h.pos
  have hm := h.upper
  have hu := h.clear
  unfold dampingCap
  positivity

namespace Site
variable (p : Site d k M w f g x m)
include p

theorem damping_bounds (hs : s ∈ band) :
    damping f g w x m s ∈ Ioc 0 (dampingCap k M f w) := by
  have hc := p.ref.cpos
  have hm := p.ref.upper
  have hk := p.ref.pos
  have hu := p.ref.clear
  have hv := p.scaled_range hs
  have he := p.real_range hs
  have hv' := (half_pos hk).trans_le hv.1
  have he' := hk.trans_le he.1
  have ha := second_pos p.ref.valid p.ref.speed p.level
  unfold damping dampingCap
  refine ⟨by positivity,?_⟩
  have hlow : 1/M^2 ≤ f.second w x := (div_le_iff₀ (sq_pos_of_pos hm)).mpr
    (p.ref.high_second p.level)
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (mul_le_mul hlow (pow_le_pow_left₀ (half_pos hk).le hv.1 2) (sq_nonneg _) ha.le)
  exact mul_le_mul_of_nonneg_left (by linarith only [he.2,hv.2]) (by positivity)

theorem denom_bound (hs : s ∈ band) :
    f.second w x * (B x*target f g x m s)^2 ≤ (1+B x*clearance k M/k)^2 := by
  have hk := p.ref.pos
  have hb := p.bpos
  have hc := p.ref.clear
  have hv : k ≤ B x * f.vel sLow x := ((p.ref.read.read _ low_band).slope _ p.level).1
  have he := (abs_le.mp (p.ref.target_range (x := x) p.other p.bound hs low_band)).2
  have hl : B x*target f g x m s ≤ (1+B x*clearance k M/k)*(B x * f.vel sLow x) := by
    have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ B x*clearance k M/k by positivity)
    rw [div_mul_cancel₀ _ hk.ne'] at hh
    linarith only [mul_le_mul_of_nonneg_left he hb.le,hh]
  have h₂ := pow_le_pow_left₀ ((half_pos hk).le.trans (p.lower s hs)) hl 2
  rw [mul_pow (1+B x*clearance k M/k)] at h₂
  have hu := mul_le_mul_of_nonneg_left h₂ (second_pos p.ref.valid p.ref.speed p.level).le
  exact hu.trans (by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) (p.ref.low_second p.level))

theorem numer_bound (hs : s ∈ band) :
    2 * (f.mean w 0*k + 1 - f.mean w 0*B x*clearance k M) ≤
      2*f.mean w 0 * (B x * g.vel s x + B x * target f g x m s) := by
  have hh := (p.ref.base.anchor.harmonic p.ref.base.low p.ref.speed p.level).2
  have hr := (abs_le.mp (p.ref.target_range (x := x) p.other p.bound hs high_band)).1
  have hu := mul_le_mul_of_nonneg_left hr (mul_pos p.ref.cpos p.bpos).le
  have he := mul_le_mul_of_nonneg_left (p.real_range hs).1 p.ref.cpos.le
  linarith only [hu,he,hh]

end Site

end Radial

end PeriodicFronts
