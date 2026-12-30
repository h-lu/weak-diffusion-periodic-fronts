module
public import Solutions.SquareLowerPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The lower translation increases the averaged square pressure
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

namespace Lower
variable (h : Lower d w f g m y)
include h

theorem final_short (hh : 8*offset f g (-m) sHigh ≤ span f) :
    lowerPath f g m y w 1 ≤ -(3/4)*(highGap f w y * offset f g (-m) sHigh) := by
  have he : 8*(f.vel sHigh y - velocity g (f.u y+m) sHigh) ≤
      f.vel sHigh y - f.vel sLow y := by
    rw [reverse_shift]
    exact hh.trans_eq (by unfold Shape.vel span; ring)
  have hi := end_short h.low_pos h.low_under (h.bound.velocity_rev high_band y)
    he (h.base.ratio h.atLevel).1
  rw [reverse_shift] at hi
  unfold lowerPath
  rw [pair_one,← mul_assoc]
  exact hi

theorem final_half :
    lowerPath f g m y w 1 ≤ -(1/2)*(highGap f w y * offset f g (-m) sHigh) := by
  have hi := end_half (h.domain.pos h.other high_band) (h.bound.velocity_rev high_band y) h.top
  rw [reverse_shift] at hi
  unfold lowerPath
  rw [pair_one,← mul_assoc]
  exact hi

theorem gain :
    1/1000*(highGap f w y * offset f g (-m) sHigh) ≤
      response g w (meanSq f w y) (f.u y + m) := by
  have ho := h.bound.offset_nn _ high_band
  have hh := mul_nonneg h.high.le ho
  have he : action w (lowerPath f g m y w) ≤ -(1/1000)*(highGap f w y*offset f g (-m) sHigh) := by
    refine budget h.base.speed (pair_cont h.valid h.other h.dom h.domain _)
      hh h.start (fun _ ht => h.late ht) ?_
    rcases le_total (8*offset f g (-m) sHigh) (span f) with hi|hi
    · refine Or.inl ⟨h.final_short hi,fun _ ht => ?_⟩
      exact (h.early ht).trans (h.base.early_exp h.atLevel ho ht
        (h.base.pull h.other h.bound ht h.reached))
    refine Or.inr ⟨h.final_half,fun _ ht => ?_⟩
    exact (h.early ht).trans (h.base.early_cap h.atLevel hi ht.1
      (clipped_linear h.valid g m ht))
  unfold lowerPath at he
  rw [pair_action h.valid h.other h.dom h.domain h.base.speed,
    mean_vanish h.valid h.base.speed h.atLevel] at he
  linarith only [he]

end Lower

theorem Base.lower_response (h : Base d w f) (hg : g.Valid d) (hu : Upper f g (-m))
    (hy : y ∈ levels) (hp : admissible g (f.u y+m)) :
    0 ≤ response g w (meanSq f w y) (f.u y + m) ∧
    (0 < offset f g (-m) sHigh → 0 < response g w (meanSq f w y) (f.u y + m)) := by
  rcases le_total (meanSq f w y) (sqInv (velocity g (f.u y+m) sHigh)) with ha|ha
  · have he := response_lower hg h.speed hp ha
    exact ⟨he.le,fun _ => he⟩
  have hh : Lower d w f g m y := ⟨h,hg,hu,hy,hp,ha⟩
  exact ⟨(mul_nonneg (by norm_num : (0:ℝ) ≤ 1/1000)
    (mul_nonneg hh.high.le (hu.offset_nn _ high_band))).trans hh.gain,
    fun he => (mul_pos (by norm_num : (0:ℝ) < 1/1000)
      (mul_pos hh.high he)).trans_le hh.gain⟩

end Radial

end PeriodicFronts
