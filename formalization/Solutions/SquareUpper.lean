module
public import Solutions.SquarePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The upper translation reduces the averaged square pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

namespace Base
variable (h : Base d w f)
include h

open Stationary
variable (hg : g.Valid d) (hu : Upper g f m) (hy : y ∈ levels)
include hg hu hy

theorem upper_late (ht : t ∈ Icc (0:ℝ) 1) :
    let F := pair g f (f.u y + m) (f.u y) (meanSq f w y)
    F 1 - F t ≤ 106/100 * (highGap f w y * offset g f m sHigh) * (1-t) := by
  have hs := level_mem ht
  have hx : velocity g (f.u y+m) (level t) ≤ velocity g (f.u y+m) sHigh :=
    (mono_velocity hg _).monotoneOn hs high_band hs.2
  have hv : f.vel (level t) y ≤ f.vel sHigh y :=
    (mono_velocity h.valid (f.u y)).monotoneOn hs high_band hs.2
  have he := h.excess_length (hu.offset_nn sHigh high_band) ht (h.push hg hu ht)
  conv_lhs at he => rw [← forward_shift g f m (level t) y,← forward_shift g f m sHigh y]
  have ha := (mean_inside h.valid h.speed hy).2
  have hl : sec (meanSq f w y) (f.vel sHigh y) (velocity g (f.u y+m) sHigh) ≤ 0 :=
    (sec_forward (h.valid.vel_pos high_band hy) (hu.velocity high_band y) _).trans
      (neg_nonpos.mpr ha.le)
  have hb := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 106/100)
    (hu.offset_nn _ high_band)) (sub_nonneg.mpr ht.2)
  have hh := late_cost (h.valid.vel_pos hs hy) (hu.velocity hs y) hx hv
    (hu.velocity high_band y) hl hb le_rfl ha.le he
  dsimp only
  rw [pair_one,pair_eval]
  change diff _ _ (f.vel sHigh y) - diff _ _ (f.vel (level t) y) ≤ _
  refine hh.trans_eq ?_
  unfold highGap powerAt
  ring

theorem upper_action (ha : meanSq f w y ≤ sqInv (velocity g (f.u y + m) sLow)) :
    response g w (meanSq f w y) (f.u y + m) ≤
      -(1/1000) * (highGap f w y * offset g f m sHigh) := by
  let a := meanSq f w y
  let F := pair g f (f.u y+m) (f.u y) a
  have hf : admissible f (f.u y) := h.valid.vel_pos low_band hy
  have hp : admissible g (f.u y+m) := lt_of_lt_of_le hf (hu.velocity low_band y)
  have ho := hu.offset_nn _ high_band
  have hh := mul_nonneg (mean_inside h.valid h.speed hy).2.le ho
  have h₀ : 0 ≤ F 0 := by
    rw [show F 0 = _ from pair_zero g f (f.u y+m) (f.u y) a]
    exact diff_nn (h.valid.vel_pos low_band hy) (hu.velocity low_band y) ha
  have h₁ : F 1 ≤ -(3/4)*(highGap f w y*offset g f m sHigh) := by
    have he := end_full (h.valid.vel_pos high_band hy) (hu.velocity high_band y) a
    rw [forward_shift] at he
    rw [show F 1 = _ from pair_one g f (f.u y+m) (f.u y) a]
    change diff a _ (f.vel sHigh y) ≤ _
    change diff a _ _ ≤ -highGap f w y * offset g f m sHigh at he
    linarith only [hh,he]
  have he : action w F ≤ -(1/1000)*(highGap f w y*offset g f m sHigh) := by
    refine budget h.speed (pair_cont hg h.valid hp hf a) hh h₀ (fun _ ht =>
      h.upper_late hg hu hy ht) (Or.inl ⟨h₁,?_⟩)
    intro t ht
    have hs := level_mem ht
    have hv : f.vel sLow y ≤ f.vel (level t) y :=
      (mono_velocity h.valid (f.u y)).monotoneOn low_band hs hs.1
    have hi := diff_upper (a := a) (h.valid.vel_pos low_band hy) hv (hu.velocity hs y)
    rw [forward_shift] at hi
    apply le_trans (sub_le_self _ h₀)
    exact hi.trans (h.early_exp hy ho ht (h.push hg hu ht))
  rw [show action w F = _ from pair_action hg h.valid hp hf h.speed a,show a = meanSq f w y from rfl,
    mean_vanish h.valid h.speed hy,sub_zero] at he
  exact he

theorem upper_response :
    response g w (meanSq f w y) (f.u y + m) ≤ 0 ∧
    (0 < offset g f m sHigh → response g w (meanSq f w y) (f.u y + m) < 0) := by
  have hp : admissible g (f.u y+m) :=
    lt_of_lt_of_le (h.valid.vel_pos low_band hy) (hu.velocity low_band y)
  rcases le_total (sqInv (velocity g (f.u y+m) sLow)) (meanSq f w y) with ha|ha
  · have he := response_upper hg h.speed hp ha
    exact ⟨he.le,fun _ => he⟩
  have hh := h.upper_action hg hu hy ha
  have hl := (mean_inside h.valid h.speed hy).2
  exact ⟨hh.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (mul_nonneg hl.le (hu.offset_nn _ high_band))),
    fun he => hh.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (mul_pos hl he))⟩

end Base

end Radial

end PeriodicFronts
