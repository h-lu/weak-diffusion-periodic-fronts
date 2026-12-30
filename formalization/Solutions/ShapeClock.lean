module
public import Solutions.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Secant bounds for the actual frozen observation and its crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f g : Shape} {s : ℝ} {w : ℝ → ℝ}

theorem B_anti : AntitoneOn B levels := by
  intro a ha b _ hab
  exact sub_le_sub_left (pow_le_pow_left₀ ha.1 hab 2) _

theorem Plan.Anchor.valid (h : Anchor d w f) : f.Valid d := h.1.1 0

theorem Plan.Anchor.constant (h : Anchor d w f) (hs : floorS d < sLow) (hw : Speed w)
    (hy : y ∈ levels) : f.mean w y = f.mean w 0 := by
  have hh := ((h.1.averaged hs hw 0).2.2 _ hy).2.unique (hasDerivAt_const (0:ℝ) (f.M y))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))

namespace Plan.Shape

def vel (f : Shape) (s y : ℝ) := f.u y + f.r s
def positionAt (f : Shape) (s : ℝ) := frozenInverse f.u f.r s

namespace Valid
variable (h : f.Valid d)
include h

theorem vel_pos (hs : s ∈ band) (hy : y ∈ levels) : 0 < f.vel s y :=
  pos_of_mul_pos_right ((h.frozen_at hs).1 _ hy) (B_pos (levels_open hy)).le

theorem r_cont : ContinuousOn f.r band := h.1.2.2.2.2.1

theorem vel_cont (s : ℝ) : ContinuousOn (f.vel s) levels :=
  h.1.1.add continuousOn_const

theorem shift_rate (hs : s ∈ Ioo sLow sHigh) : HasDerivAt f.r (f.j s) s :=
  (h.frozen_at (Ioo_subset_Icc_self hs)).2.2.2.2.2.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

theorem shift_bounds (hs : s ∈ band) (ht : t ∈ band) :
    B (f.z s) * (f.r t-f.r s) ≤ t-s ∧ t-s ≤ B (f.z t) * (f.r t-f.r s) := by
  constructor
  · linarith only [h.active hs,(h.2.2 _ ht _ (h.level hs)).2.1]
  linarith only [h.active ht,(h.2.2 _ hs _ (h.level ht)).2.1]

theorem r_strict : StrictMonoOn f.r band := by
  intro s hs t ht hst
  exact sub_pos.mp (pos_of_mul_pos_right
    ((sub_pos.mpr hst).trans_le (h.shift_bounds hs ht).2) (B_pos (levels_open (h.level ht))).le)

theorem z_anti : AntitoneOn f.z band := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|hh
  · exact le_rfl
  have hd := sub_pos.mpr (h.r_strict hs ht hh)
  obtain ⟨h₁,h₂⟩ := h.shift_bounds hs ht
  have he := le_of_mul_le_mul_right (h₁.trans h₂) hd
  unfold B at he
  by_contra! hi
  exact (pow_lt_pow_left₀ hi (h.level hs).1 (by decide : (2 : ℕ) ≠ 0)).not_ge
    (by linarith only [he])

theorem j_anti : AntitoneOn f.j band := by
  intro s hs t ht hst
  exact one_div_le_one_div_of_le (B_pos (levels_open (h.level hs)))
    (B_anti (h.level ht) (h.level hs) (h.z_anti hs ht hst))

theorem pos_inc (hs : s ∈ band) :
    StrictMonoOn (shapePosition f.evenSlope (f.r s)) levels := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun _ hy => (shapePosition_deriv h.slope_cont _ (levels_open hy)).continuousAt.continuousWithinAt)
  intro y hy
  have hi := interior_subset hy
  rw [(shapePosition_deriv h.slope_cont _ (levels_open hi)).deriv,f.evenSlope_eq hi]
  exact h.vel_pos hs hi

theorem position_nonneg (hs : s ∈ band) (hy : y ∈ levels) : 0 ≤ f.positionAt s y := by
  rw [positionAt,h.position s hy]
  exact (shapePosition_zero _ _).ge.trans ((h.pos_inc hs).monotoneOn zero_level hy hy.1)

theorem crossing (hs : s ∈ band) : f.positionAt s (f.z s) = |d| :=
  (h.frozen_at hs).2.2.2.2.1

theorem position_change (s t : ℝ) (hy : y ∈ levels) :
    f.positionAt t y = f.positionAt s y + (f.r t-f.r s)*y := by
  rw [positionAt,positionAt,h.position t hy,h.position s hy,shapePosition,shapePosition]
  ring

theorem outside_eq (hs : s ∈ band) :
    s-floorS d = 2*(∫ y in Ico (f.z s) 1, (1-y)*f.vel s y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hh⟩ := h.1
  exact (hh _ hs).2.2.2.2.2.1

theorem crossing_bound (hs : s ∈ band) :
    (s-sLow) * f.z s ≤ B (f.z s)*|d| := by
  have hz := h.level hs
  have he := h.crossing hs
  rw [h.position_change sLow s hz] at he
  have hin := h.position_nonneg low_band hz
  have hb := B_pos (levels_open hz)
  calc
    _ ≤ B (f.z s)*(f.r s-f.r sLow)*f.z s :=
      mul_le_mul_of_nonneg_right (h.shift_bounds low_band hs).2 hz.1
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [he,hin]) hb.le

end Valid
end Plan.Shape
end PeriodicFronts
