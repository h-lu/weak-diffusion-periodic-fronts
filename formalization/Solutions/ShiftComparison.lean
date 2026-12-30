module
public import Solutions.ShiftCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Backward comparison on the observed interval with truncation on the lower side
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

theorem shift_rate (hg : g.Valid d) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun v => g.r (level v)) (Cubic.width*g.j (level t)) t :=
  ((hg.shift_rate (level_in ht)).comp t (level_deriv t)).congr_deriv (mul_comm _ _)

theorem backward_bound (hf : f.Valid d) (hg : g.Valid d) (ht : t ∈ Icc (0:ℝ) 1)
    (he : ∀ s ∈ Ioo t 1,
      Cubic.width * (f.j (level s) - g.j (level s)) ≤ a * offset g f m (level s)) :
    offset g f m (level t) ≤ offset g f m sHigh * exp (a*(1-t)) := by
  let F := fun u => offset g f m (level u) * exp (a*(u-t))
  have hc : ContinuousOn F (Icc t 1) :=
    (((continuousOn_const.add (Reset.compose_level hg.r_cont)).sub (Reset.compose_level hf.r_cont)).mono
      (Icc_subset_Icc ht.1 le_rfl)).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id'.sub continuous_const))).continuousOn
  have hd {u : ℝ} (hu : u ∈ Ioo t 1) :
      HasDerivAt F ((Cubic.width*g.j (level u)-Cubic.width*f.j (level u)) * exp (a*(u-t))
        + offset g f m (level u) * (exp (a*(u-t))*a)) u := by
    have hi : u ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_lt hu.1,hu.2⟩
    have hp := (((hasDerivAt_id' u).sub_const t).const_mul a).exp
    rw [mul_one] at hp
    exact (((shift_rate hg hi).const_add m).fun_sub (shift_rate hf hi)).fun_mul hp
  have hm : MonotoneOn F (Icc t 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun _ hu => (hd hu).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    rw [(hd hu).deriv]
    linarith only [mul_le_mul_of_nonneg_right (he u hu) (exp_pos (a*(u-t))).le]
  have hh := hm (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2
  simpa only [F,sub_self,mul_zero,Real.exp_zero,mul_one,level_one] using hh

def clipped (f g : Shape) (m s : ℝ) :=
  min (offset f g (-m) s) (f.r s - f.r sLow)

theorem clipped_nn (hf : f.Valid d) (hu : Upper f g (-m)) (hs : s ∈ band) :
    0 ≤ clipped f g m s := le_min (hu.offset_nn s hs)
      (sub_nonneg.mpr (hf.r_strict.monotoneOn low_band hs hs.1))

theorem clipped_linear (hf : f.Valid d) (g : Shape) (m : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    clipped f g m (level t) ≤ length f * t := by
  refine (min_le_right _ _).trans ?_
  have he := (hf.shift_bounds low_band (level_mem ht)).1
  have hp := B_pos (levels_open (hf.level low_band))
  unfold length
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  unfold level at *
  linarith only [he]

namespace Base
variable (h : Base d w f) (hg : g.Valid d)
include h hg

theorem push (hu : Upper g f m) (ht : t ∈ Icc (0:ℝ) 1) :
    offset g f m (level t) ≤ offset g f m sHigh * exp (growth f w*(1-t)) :=
  backward_bound h.valid hg ht fun _ hs =>
    h.forward hg hu (level_mem ⟨ht.1.trans hs.1.le,hs.2.le⟩)

theorem pull_inside (hu : Upper f g (-m)) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : f.r sLow ≤ m+g.r (level t)) :
    offset f g (-m) (level t) ≤ offset f g (-m) sHigh * exp (growth f w*(1-t)) := by
  apply backward_bound hg h.valid ht
  intro s hs
  have hi := level_mem (show s ∈ Icc (0:ℝ) 1 from ⟨ht.1.trans hs.1.le,hs.2.le⟩)
  exact h.backward hg hu hi (hh.trans (add_le_add le_rfl
    (hg.r_strict.monotoneOn (level_mem ht) hi (level_inc.monotone hs.1.le))))

theorem pull (hu : Upper f g (-m)) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : f.r sLow ≤ m+g.r sHigh) :
    clipped f g m (level t) ≤ offset f g (-m) sHigh * exp (growth f w*(1-t)) := by
  rcases le_total (f.r sLow) (m+g.r (level t)) with hz|hz
  · exact (min_le_left _ _).trans (h.pull_inside hg hu ht hz)
  have hc : ContinuousOn (fun s => m+g.r (level s)) (Icc t 1) :=
    (continuousOn_const.add (Reset.compose_level hg.r_cont)).mono (Icc_subset_Icc ht.1 le_rfl)
  obtain ⟨u,hu',he⟩ := intermediate_value_Icc ht.2 hc
    (show f.r sLow ∈ Icc (m+g.r (level t)) (m+g.r (level 1)) from
      ⟨hz,by rw [level_one]; exact hh⟩)
  change m+g.r (level u) = f.r sLow at he
  have hi : u ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hu'.1,hu'.2⟩
  have h₁ : clipped f g m (level t) ≤ offset f g (-m) (level u) := by
    refine (min_le_right _ _).trans ?_
    have hv := h.valid.r_strict.monotoneOn (level_mem ht) (level_mem hi) (level_inc.monotone hu'.1)
    unfold offset
    linarith only [he,hv]
  exact h₁.trans ((h.pull_inside hg hu hi he.ge).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hu'.1 _) h.rate_nonneg))
        (hu.offset_nn _ high_band)))
end Base

end Radial

end PeriodicFronts
