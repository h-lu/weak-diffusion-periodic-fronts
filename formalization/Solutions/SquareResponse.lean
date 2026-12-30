module
public import Solutions.SquareBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Evaluation of a translated pressure response at the physical clock
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

def admissible (g : Shape) (u : ℝ) := 0 < velocity g u sLow

def response (g : Shape) (w : ℝ → ℝ) (a u : ℝ) :=
  total g w (fun s => sqInv (velocity g u s) - a)

def path (g : Shape) (u a t : ℝ) := primitive a (velocity g u (level t))

theorem mono_velocity (hg : g.Valid d) (u : ℝ) : StrictMonoOn (velocity g u) band :=
  fun _ hs _ ht hst => add_lt_add_of_le_of_lt le_rfl (hg.r_strict hs ht hst)

theorem admissible.pos (hu : admissible g u) (hg : g.Valid d) (hs : s ∈ band) :
    0 < velocity g u s :=
  lt_of_lt_of_le hu ((mono_velocity hg u).monotoneOn low_band hs hs.1)

theorem admissible.inc (hu : admissible g u) (hv : u ≤ v) : admissible g v :=
  lt_of_lt_of_le hu (add_le_add hv le_rfl)

theorem path_cont (hg : g.Valid d) (hu : admissible g u) (a : ℝ) :
    ContinuousOn (path g u a) (Icc 0 1) :=
  Reset.compose_level (prim_cont hg a hu)

theorem square_cont (hg : g.Valid d) (hu : admissible g u) (a : ℝ) :
    ContinuousOn (fun s => sqInv (velocity g u s)-a) band :=
  (continuousOn_const.div ((vel_cont hg u).pow 2)
    (fun _ hs => (sq_pos_of_pos (hu.pos hg hs)).ne')).sub continuousOn_const

theorem action_path (hg : g.Valid d) (hw : Speed w) (hu : admissible g u) (a : ℝ) :
    action w (path g u a) = response g w a u := by
  let F := fun t => Cubic.width*(g.j (level t)*(sqInv (velocity g u (level t))-a))
  have hi : ContinuousOn F (Icc 0 1) :=
    continuousOn_const.mul (Reset.compose_level (hg.j_cont.mul (square_cont hg hu a)))
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (path g u a) (F t) t := by
    exact ((prim_deriv hg a (level_in ht) (hu.pos hg (level_mem (Ioo_subset_Icc_self ht)))).comp
      t (level_deriv t)).congr_deriv (mul_comm _ _)
  rw [action_ibp hw (path_cont hg hu a) hi he,response,total,Reset.normalize]
  apply intervalIntegral.integral_congr
  intro t _
  unfold F W
  ring

theorem response_actual (hg : g.Valid d) (hw : Speed w) (hy : y ∈ levels) (a : ℝ) :
    response g w a (g.u y) = g.travel w * (meanSq g w y - a) := by
  have hh := total_shift hg hw (power_band hg hy) 1 (-a)
  simp only [one_mul,← sub_eq_add_neg] at hh
  rw [total_power hg hw hy] at hh
  change total g w (fun s => powerAt g y s-a) = _
  rw [hh]
  ring

theorem action_stationary (hf : f.Valid d) (hw : Speed w) (hy : y ∈ levels) :
    action w (path f (f.u y) (meanSq f w y)) = 0 := by
  have hu : admissible f (f.u y) := hf.vel_pos low_band hy
  rw [action_path hf hw hu,response_actual hf hw hy,sub_self,mul_zero]

theorem response_strict (hg : g.Valid d) (hw : Speed w) (a : ℝ) (hu : admissible g u)
    (huv : u < v) : response g w a v < response g w a u := by
  have hv := hu.inc huv.le
  apply band_lt ((hg.travel_cont hw).mul (square_cont hg hv a))
    ((hg.travel_cont hw).mul (square_cont hg hu a))
  · exact fun s hs => mul_le_mul_of_nonneg_left
      (sub_le_sub (weak_sq (hu.pos hg hs) (add_le_add huv.le le_rfl)) le_rfl)
      (Reset.typical hg hw hs).le
  exact ⟨sLow,low_band,mul_lt_mul_of_pos_left
    (sub_lt_sub_right (strict_sq (hu.pos hg low_band)
      (add_lt_add_of_lt_of_le huv le_rfl)) a) (Reset.typical hg hw low_band)⟩

theorem response_upper (hg : g.Valid d) (hw : Speed w) (hu : admissible g u)
    (ha : sqInv (velocity g u sLow) ≤ a) : response g w a u < 0 := by
  have hi := mono_velocity hg u
  have hc := (hg.travel_cont hw).mul (square_cont hg hu a)
  have he : (∫ _ in band, (0:ℝ)) = 0 := by simp
  rw [← he]
  apply band_lt hc continuousOn_const
  · intro s hs
    exact mul_nonpos_of_nonneg_of_nonpos (Reset.typical hg hw hs).le (sub_nonpos.mpr
      ((weak_sq hu (hi.monotoneOn low_band hs hs.1)).trans ha))
  exact ⟨sHigh,high_band,mul_neg_of_pos_of_neg (Reset.typical hg hw high_band)
    (sub_neg.mpr ((strict_sq hu (hi low_band high_band band_order)).trans_le ha))⟩

theorem response_lower (hg : g.Valid d) (hw : Speed w) (hu : admissible g u)
    (ha : a ≤ sqInv (velocity g u sHigh)) : 0 < response g w a u := by
  have hi := mono_velocity hg u
  have hc := (hg.travel_cont hw).mul (square_cont hg hu a)
  have he : (∫ _ in band, (0:ℝ)) = 0 := by simp
  rw [← he]
  apply band_lt continuousOn_const hc
  · intro s hs
    exact mul_nonneg (Reset.typical hg hw hs).le (sub_nonneg.mpr
      (ha.trans (weak_sq (hu.pos hg hs) (hi.monotoneOn hs high_band hs.2))))
  exact ⟨sLow,low_band,mul_pos (Reset.typical hg hw low_band)
    (sub_pos.mpr (ha.trans_lt (strict_sq hu (hi low_band high_band band_order))))⟩

end Radial

end PeriodicFronts
