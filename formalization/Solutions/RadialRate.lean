module
public import Solutions.RadialVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrated inequalities at the two signed contacts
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

namespace Site
variable (p : Site d k M w f g x m)
include p

theorem duration : 0 < g.travel w := p.valid.travel_pos p.ref.speed

theorem upper_correction (hu : Upper g f m) : correction f g w x m ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (p.ref.coeff_pos p.level).le
      (p.ref.base.upper_response p.valid hu p.level).1) p.duration.le

theorem lower_correction (hu : Upper f g (-m)) : 0 ≤ correction f g w x m :=
  div_nonneg (mul_nonneg (p.ref.coeff_pos p.level).le
    (p.ref.base.lower_response p.valid hu p.level p.domain).1) p.duration.le

theorem upper_rate (q : Slide k M δ g f x m) (hδ : 0 < δ)
    (he : ResidualAt k f g w x m L) :
    radialRate g w x - 2*f.mean w 0 ≤ correction f g w x m + δ*L := by
  have hh := total_le p.valid p.ref.speed p.actual_cont (p.translated_cont _)
    (fun _ hs => p.upper_term q hδ he hs)
  rw [p.actual_total,p.translated_total] at hh
  exact le_of_mul_le_mul_left hh p.duration

theorem lower_rate (q : Slide k M δ f g x (-m)) (hδ : 0 < δ)
    (he : ResidualAt k f g w x m L) :
    correction f g w x m - δ*L ≤ radialRate g w x - 2*f.mean w 0 := by
  have hh := total_le p.valid p.ref.speed (p.translated_cont _) p.actual_cont
    (fun _ hs => p.lower_term q hδ he hs)
  rw [p.actual_total,p.translated_total,← sub_eq_add_neg] at hh
  exact le_of_mul_le_mul_left hh p.duration

theorem upper_estimate (q : Slide k M δ g f x m) (hδ : 0 < δ)
    (he : ResidualAt k f g w x m L) :
    radialRate g w x - 2*f.mean w 0 ≤ δ*L := by
  linarith only [p.upper_rate q hδ he,p.upper_correction q.upper]

theorem lower_estimate (q : Slide k M δ f g x (-m)) (hδ : 0 < δ)
    (he : ResidualAt k f g w x m L) :
    2*f.mean w 0 - radialRate g w x ≤ δ*L := by
  linarith only [p.lower_rate q hδ he,p.lower_correction q.upper]

end Site

end Radial

end PeriodicFronts
