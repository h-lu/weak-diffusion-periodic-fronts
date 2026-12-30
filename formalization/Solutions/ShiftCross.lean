module
public import Solutions.ShiftRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison at the actual observation points on the two sides
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary

theorem position_order (hf : f.Valid d) (hs : s ∈ band)
    (hx : x ∈ levels) (hy : y ∈ levels) (he : f.positionAt s x ≤ f.positionAt s y) :
    x ≤ y := by
  rw [Shape.positionAt,hf.position s hx,hf.position s hy] at he
  exact (hf.pos_inc hs).le_iff_le hx hy |>.mp he

theorem jac_order (hf : f.Valid d) (hg : g.Valid d) (hs : s ∈ band) (hz : f.z s ≤ g.z s) :
    f.j s ≤ g.j s :=
  one_div_le_one_div_of_le (B_pos (levels_open (hg.level hs)))
    (B_anti (hf.level hs) (hg.level hs) hz)

namespace Base
variable (h : Base d w f) (hg : g.Valid d)
include h hg

theorem forward (hu : Upper g f m) (hs : s ∈ band) :
    Cubic.width * (f.j s - g.j s) ≤ growth f w * offset g f m s := by
  have hf := h.valid
  have ha := hu.offset_nn s hs
  rcases le_total (g.z s) (f.z s) with hz|hz
  · have hu' := hf.z_anti low_band hs hs.1
    have he := hu.pos s hs (g.z s) (Or.inl rfl)
    have hi := h.integral_lower hs (hg.level hs) (hf.level hs) hz
    rw [hg.crossing hs] at he
    rw [hf.crossing hs] at hi
    exact h.spread (hg.level hs) (hf.level hs) hz hu' ha (by
      linarith only [hi,he,mul_le_mul_of_nonneg_left (hz.trans hu') ha])
  exact (mul_nonpos_of_nonneg_of_nonpos Cubic.width_pos.le
    (sub_nonpos.mpr (jac_order hf hg hs hz))).trans (mul_nonneg h.rate_nonneg ha)

theorem inside (hu : Upper f g (-m)) (hs : s ∈ band)
    (he : f.r sLow ≤ m + g.r s) : g.z s ≤ f.z sLow := by
  have ha := hu.pos s hs (g.z s) (Or.inr rfl)
  rw [hg.crossing hs] at ha
  apply position_order h.valid low_band (hg.level hs) h.level_low
  rw [h.valid.position_change s sLow (hg.level hs),h.valid.crossing low_band]
  unfold offset at ha
  linarith only [ha,mul_le_mul_of_nonneg_right he (hg.level hs).1]

theorem backward (hu : Upper f g (-m)) (hs : s ∈ band)
    (hh : f.r sLow ≤ m + g.r s) :
    Cubic.width * (g.j s - f.j s) ≤ growth f w * offset f g (-m) s := by
  have hf := h.valid
  have ha := hu.offset_nn s hs
  rcases le_total (f.z s) (g.z s) with hz|hz
  · have hu' := h.inside hg hu hs hh
    have he := hu.pos s hs (g.z s) (Or.inr rfl)
    have hi := h.integral_lower hs (hf.level hs) (hg.level hs) hz
    rw [hg.crossing hs] at he
    rw [hf.crossing hs] at hi
    exact h.spread (hf.level hs) (hg.level hs) hz hu' ha (by
      linarith only [hi,he,mul_le_mul_of_nonneg_left hu' ha])
  exact (mul_nonpos_of_nonneg_of_nonpos Cubic.width_pos.le
    (sub_nonpos.mpr (jac_order hg hf hs hz))).trans (mul_nonneg h.rate_nonneg ha)
end Base

end Radial

end PeriodicFronts
