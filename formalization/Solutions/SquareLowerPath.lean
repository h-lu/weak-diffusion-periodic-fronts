module
public import Solutions.SquareUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of the clipped and physical paths on the lower side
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

structure Lower (d : ℝ) (w : ℝ → ℝ) (f g : Shape) (m y : ℝ) : Prop where
  base : Base d w f
  other : g.Valid d
  bound : Upper f g (-m)
  atLevel : y ∈ levels
  domain : admissible g (f.u y+m)
  top : sqInv (velocity g (f.u y + m) sHigh) ≤ meanSq f w y

def lowerPath (f g : Shape) (m y : ℝ) (w : ℝ → ℝ) :=
  pair f g (f.u y) (f.u y+m) (meanSq f w y)

def cutVel (f g : Shape) (m y s : ℝ) :=
  max (velocity g (f.u y + m) s) (f.vel sLow y)

namespace Lower
variable (h : Lower d w f g m y)
include h

theorem valid : f.Valid d := h.base.valid
theorem dom : admissible f (f.u y) := h.valid.vel_pos low_band h.atLevel

theorem low_pos : 0 < f.vel sLow y := h.valid.vel_pos low_band h.atLevel

theorem low_under : f.vel sLow y ≤ velocity g (f.u y + m) sHigh := by
  by_contra! hh
  have hi := strict_sq (h.domain.pos h.other high_band) hh
  have he : meanSq f w y < sqInv (f.vel sLow y) :=
    sub_pos.mp (mean_inside h.valid h.base.speed h.atLevel).1
  exact he.not_ge (hi.le.trans h.top)

theorem reached : f.r sLow ≤ m+g.r sHigh := by
  have hh := h.low_under
  unfold Shape.vel velocity at hh
  linarith only [hh]

theorem front (hs : s ∈ band) : f.vel sLow y ≤ f.vel s y :=
  (mono_velocity h.valid (f.u y)).monotoneOn low_band hs hs.1

theorem cut_le (hs : s ∈ band) : cutVel f g m y s ≤ f.vel s y :=
  max_le (h.bound.velocity_rev hs y) (h.front hs)

theorem cut_top (hs : s ∈ band) : cutVel f g m y s ≤ velocity g (f.u y+m) sHigh :=
  max_le ((mono_velocity h.other (f.u y+m)).monotoneOn hs high_band hs.2) h.low_under

theorem start : 0 ≤ lowerPath f g m y w 0 := by
  unfold lowerPath
  rw [pair_zero]
  exact diff_nn h.domain (h.bound.velocity_rev low_band y)
    (sub_pos.mp (mean_inside h.valid h.base.speed h.atLevel).1).le

theorem trim (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let V := diff (meanSq f w y) (f.vel (level t) y) (cutVel f g m y (level t))
    0 ≤ lowerPath f g m y w t - V ∧
      lowerPath f g m y w t - V ≤ lowerPath f g m y w 0 := by
  have hs := level_mem ht
  unfold lowerPath
  rw [pair_zero]
  exact clip (h.domain.pos h.other hs) h.domain
    ((mono_velocity h.other _).monotoneOn low_band hs hs.1)
    (h.bound.velocity_rev low_band y)
    (sub_pos.mp (mean_inside h.valid h.base.speed h.atLevel).1).le

theorem early (ht : t ∈ Icc (0:ℝ) 1) :
    lowerPath f g m y w t - lowerPath f g m y w 0 ≤
      lowGap f w y * clipped f g m (level t) := by
  have hs := level_mem ht
  have he := diff_upper (a := meanSq f w y) h.low_pos (le_max_right _ _)
    (h.cut_le hs)
  change diff _ _ (cutVel f g m y (level t)) ≤ lowGap f w y *
    (f.vel (level t) y - cutVel f g m y (level t)) at he
  rw [← clipped_eq g f m (level t) y]
  change _ ≤ lowGap f w y * (f.vel (level t) y - cutVel f g m y (level t))
  linarith only [he,(h.trim t ht).2]

theorem high : 0 < highGap f w y := (mean_inside h.valid h.base.speed h.atLevel).2

theorem late (ht : t ∈ Icc (0:ℝ) 1) :
    lowerPath f g m y w 1 - lowerPath f g m y w t ≤
      106/100 * (highGap f w y * offset f g (-m) sHigh) * (1-t) := by
  have hs := level_mem ht
  have ho := h.bound.offset_nn sHigh high_band
  have he := h.base.excess_length ho ht (h.base.pull h.other h.bound ht h.reached)
  conv_lhs at he => rw [← clipped_eq g f m (level t) y,← reverse_shift g f m sHigh y]
  have hx : f.vel (level t) y ≤ f.vel sHigh y :=
    (mono_velocity h.valid (f.u y)).monotoneOn hs high_band hs.2
  have hu := h.valid.vel_pos high_band h.atLevel
  have hv := h.domain.pos h.other high_band
  have hl : sec (meanSq f w y) (velocity g (f.u y+m) sHigh) (f.vel sHigh y) ≤ 0 :=
    (sec_half hu hv h.top).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.high.le)
  have hb := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 106/100)
    ho) (sub_nonneg.mpr ht.2)
  have hc : meanSq f w y - sqInv (velocity g (f.u y+m) sHigh) ≤ highGap f w y :=
    sub_le_sub le_rfl (weak_sq hv (h.bound.velocity_rev high_band y))
  have hi := late_cost (lt_of_lt_of_le h.low_pos (le_max_right _ _)) (h.cut_le hs)
    hx (h.cut_top hs) (h.bound.velocity_rev high_band y) hl hb hc h.high.le he
  have hh : lowerPath f g m y w 1 =
      diff (meanSq f w y) (f.vel sHigh y) (velocity g (f.u y+m) sHigh) :=
    pair_one _ _ _ _ _
  rw [hh]
  have hf := (h.trim t ht).1
  unfold cutVel at hf
  linarith only [hi,hf]

end Lower

end Radial

end PeriodicFronts
