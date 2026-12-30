module
public import Solutions.RadialSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed estimates for the spatial contribution to the time derivative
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

def actualTerm (f g : Shape) (w : ℝ → ℝ) (x s : ℝ) :=
  deriv g.u x / x * powerAt g x s + -(2*f.mean w 0)

def translatedTerm (f g : Shape) (w : ℝ → ℝ) (x m e s : ℝ) :=
  coeff f w x * (sqInv (target f g x m s) - meanSq f w x) + e

def correction (f g : Shape) (w : ℝ → ℝ) (x m : ℝ) :=
  coeff f w x * response g w (meanSq f w x) (f.u x + m) / g.travel w

namespace Site
variable (p : Site d k M w f g x m)
include p

theorem power_pos (hs : s ∈ band) : 0 < powerAt g x s :=
  one_div_pos.mpr (sq_pos_of_pos (p.valid.vel_pos hs p.level))

theorem upper_term (q : Slide k M δ g f x m) (hδ : 0 < δ)
    (he : ResidualAt k f g w x m L) (hs : s ∈ band) :
    actualTerm f g w x s ≤ translatedTerm f g w x m (δ*L) s := by
  obtain ⟨hu,hv⟩ := q.control p.other.regular p.ref.read.regular hδ
  rw [p.ref.coeff_eq p.inside] at hv
  have ha := mul_le_mul_of_nonneg_left hv (p.power_pos hs).le
  have hb := mul_le_mul_of_nonneg_left hu (p.slope_pos hs).le
  have hc := mul_le_mul_of_nonneg_left (p.secant_le he hs) hδ.le
  rw [actualTerm,translatedTerm,p.secant_change hs]
  linarith only [ha,hb,hc]

theorem lower_term (q : Slide k M δ f g x (-m)) (hδ : 0 < δ)
    (he : ResidualAt k f g w x m L) (hs : s ∈ band) :
    translatedTerm f g w x m (-(δ*L)) s ≤ actualTerm f g w x s := by
  obtain ⟨hu,hv⟩ := q.control p.ref.read.regular p.other.regular hδ
  rw [p.ref.coeff_eq p.inside] at hv
  have ha := mul_le_mul_of_nonneg_left hv (p.power_pos hs).le
  have hb := mul_le_mul_of_nonneg_left hu (p.slope_pos hs).le
  have hc := mul_le_mul_of_nonneg_left (p.secant_le he hs) hδ.le
  rw [actualTerm,translatedTerm,p.secant_change hs]
  linarith only [ha,hb,hc]

theorem actual_cont : ContinuousOn (actualTerm f g w x) band :=
  (continuousOn_const.mul (power_band p.valid p.level)).add continuousOn_const

theorem translated_cont (e : ℝ) : ContinuousOn (translatedTerm f g w x m e) band :=
  (continuousOn_const.mul (square_cont p.valid p.domain _)).add continuousOn_const

theorem actual_total : total g w (actualTerm f g w x) =
    g.travel w * (radialRate g w x - 2*f.mean w 0) := by
  unfold actualTerm radialRate
  rw [total_shift p.valid p.ref.speed (power_band p.valid p.level),
    total_power p.valid p.ref.speed p.level]
  ring

theorem translated_total (e : ℝ) : total g w (translatedTerm f g w x m e) =
    g.travel w * (correction f g w x m + e) := by
  unfold translatedTerm correction response target
  rw [total_shift p.valid p.ref.speed (square_cont p.valid p.domain _),
    mul_add (g.travel w),mul_div_cancel₀ _ (p.valid.travel_pos p.ref.speed).ne']

end Site

end Radial

end PeriodicFronts
