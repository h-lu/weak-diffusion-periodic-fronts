module
public import Solutions.RadialEndpointLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform response margins on a compact set of radii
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

namespace Reference
variable (h : Reference d k M w f)
include h

theorem gap_cont : ContinuousOn (highGap f w) levels :=
  ((B_cont.pow 2).continuousOn.mul (second_spatial h.valid h.speed)).sub
    (continuousOn_const.div ((h.valid.vel_cont sHigh).pow 2)
      (fun _ hx => (sq_pos_of_pos (h.valid.vel_pos high_band hx)).ne'))

theorem gap_min (hb : b ∈ levels) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Icc 0 b, a ≤ highGap f w x := by
  have hi : Icc 0 b ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hb.2⟩
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hb.1) (h.gap_cont.mono hi)
  exact ⟨_,(mean_inside h.valid h.speed (hi hy)).2,fun _ hx => hm hx⟩

theorem response_margin (hb : b ∈ levels) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ (g : Shape) (x m : ℝ), Site d k M w f g x m → x ∈ Icc 0 b →
      (Upper g f m → η ≤ offset g f m sHigh →
        response g w (meanSq f w x) (f.u x+m) ≤ -a) ∧
      (Upper f g (-m) → η ≤ offset f g (-m) sHigh →
        a ≤ response g w (meanSq f w x) (f.u x+m)) := by
  obtain ⟨A,hA,ha⟩ := h.gap_min hb
  let D := (M+clearance k M)/B b
  have hd := div_pos (add_pos h.upper h.clear) (B_pos (levels_open hb))
  refine ⟨min (endLoss D) (1/1000*(A*η)),lt_min (endLoss_pos hd) (by positivity),?_⟩
  intro g x m p hx
  have hv : velocity g (f.u x + m) sHigh ≤ D := by
    refine (le_div_iff₀' (B_pos (levels_open hb))).mpr ?_
    exact (mul_le_mul_of_nonneg_right (B_anti p.level hb hx.2) (p.pos high_band).le).trans
      (p.scaled_range high_band).2
  have hh {a : ℝ} (h0 : η ≤ a) :
      min (endLoss D) (1/1000*(A*η)) ≤ 1/1000*(highGap f w x * a) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (ha x hx) h0 hη.le (hA.le.trans (ha x hx))) (by norm_num))
  constructor
  · intro hu ho
    rcases le_total (meanSq f w x) (sqInv (velocity g (f.u x+m) sLow)) with he|he
    · linarith only [hh ho,h.base.upper_action p.valid hu p.level he]
    exact (low_loss p.valid h.speed p.domain hv he).trans (neg_le_neg (min_le_left _ _))
  intro hu ho
  rcases le_total (meanSq f w x) (sqInv (velocity g (f.u x+m) sHigh)) with he|he
  · exact (min_le_left _ _).trans (high_loss p.valid h.speed p.domain hv he)
  have hl : Lower d w f g m x := ⟨h.base,p.valid,hu,p.level,p.domain,he⟩
  exact (hh ho).trans hl.gain

end Reference

end Radial

end PeriodicFronts
