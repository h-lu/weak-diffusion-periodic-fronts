module
public import Solutions.ShapeDifference
public import Solutions.CrossingRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The same extremal translation compared at both ends of a circuit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary
namespace Aligned
variable {f g : Shape} {m s : ℝ} {w : ℝ → ℝ} (h : Aligned d f g m)
include h

theorem earlier (hx : x ∈ levels) (hy : y ∈ levels) (he : x ≤ y) :
    discrepancy f g m x ≤ 2 * discrepancy f g m y := by
  have hi := h.increasing.average hx hy he
  have hh : (1+x)*discrepancy f g m x ≤ (1+y)*discrepancy f g m y := by
    apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2))
    have ha := h.kernel hx
    have hb := h.kernel hy
    have h₁ := congrArg (fun z => (1-y)*z) ha
    have h₂ := congrArg (fun z => (1-x)*z) hb
    dsimp only [B] at h₁ h₂
    linarith only [hi,h₁,h₂]
  linarith only [hh,mul_nonneg hx.1 (h.positive hx).le,
    mul_nonneg (sub_nonneg.mpr hy.2.le) (h.positive hy).le]

theorem later (hx : x ∈ levels) (hy : y ∈ levels) (he : y ≤ x)
    (hb : B y ≤ 11/4*B x) :
    discrepancy f g m x ≤ 11/4 * discrepancy f g m y := by
  apply le_of_mul_le_mul_left _ (B_pos (levels_open hx))
  linarith only [h.kernel hx,h.kernel hy,h.increasing.decreasing hy he,
    mul_le_mul_of_nonneg_right hb (h.positive hy).le]

theorem low_ratio (hs : s ∈ band) : offset f g m s ≤ 2*offset f g m sLow := by
  rcases le_total (g.z s) (f.z sLow) with hz|hz
  · exact (h.sandwich hs).2.trans ((h.earlier (h.right.level hs)
      (h.left.level low_band) hz).trans
        (mul_le_mul_of_nonneg_left (h.sandwich low_band).1 (by norm_num)))
  have hb := B_anti (h.left.level low_band) (h.right.level hs) hz
  have ht := (h.left.shift_bounds low_band hs).1.trans (h.right.shift_bounds low_band hs).2
  have hr := sub_nonneg.mpr (h.right.r_strict.monotoneOn low_band hs hs.1)
  have hi := le_of_mul_le_mul_left (ht.trans (mul_le_mul_of_nonneg_right hb hr))
    (B_pos (levels_open (h.left.level low_band)))
  have hp := h.offset_pos low_band
  unfold offset at hp ⊢
  linarith only [hi,hp]

theorem high_ratio (hf : Anchor d w f) (hg : Anchor d w g) (hs : floorS d < sLow)
    (hw : Speed w) (hc : g.mean w 0 ≤ f.mean w 0) (hb : s ∈ Icc early sHigh) :
    offset f g m s ≤ 11/4*offset f g m sHigh := by
  have hm : s ∈ band := ⟨early_mem.1.le.trans hb.1,hb.2⟩
  have h₁ := (h.sandwich hm).2
  have h₂ := (h.sandwich high_band).1
  have hx := h.right.level hm
  have hy := h.left.level high_band
  rcases le_total (g.z s) (f.z sHigh) with hz|hz
  · linarith only [h₁,h₂,h.earlier hx hy hz,h.positive hy]
  exact h₁.trans ((h.later hx hy hz (hf.high_cross_ratio hs hw hg hc hb)).trans
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)))

theorem min_offset : ∃ a : ℝ, 0 < a ∧ ∀ s ∈ band, a ≤ offset f g m s := by
  have hc : ContinuousOn (offset f g m) band :=
    (continuousOn_const.add h.left.r_cont).sub h.right.r_cont
  obtain ⟨s,hs,hh⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr band_order.le) hc
  exact ⟨_,h.offset_pos hs,fun _ ht => hh ht⟩

end Aligned

/-- A single level works for both endpoint comparisons. -/
structure TestLevel (f g : Shape) (y : ℝ) : Prop where
  level : y ∈ levels
  positive : ∀ s ∈ band, g.vel s y < f.vel s y
  lower : ∀ s ∈ band, f.vel s y - g.vel s y ≤ 14/5*(f.vel sLow y - g.vel sLow y)
  upper : ∀ s ∈ Icc early sHigh, f.vel s y - g.vel s y ≤
    14/5*(f.vel sHigh y - g.vel sHigh y)

theorem test_level {f g : Shape} {w : ℝ → ℝ} (hf : Anchor d w f) (hg : Anchor d w g)
    (hs : floorS d < sLow) (hw : Speed w) (hc : g.mean w 0 ≤ f.mean w 0)
    (hne : ¬ SameShape f g) : ∃ y, TestLevel f g y := by
  let S := (fun y => f.u y - g.u y) '' levels
  have hi : S.Nonempty := ⟨_,mem_image_of_mem _ zero_level⟩
  have hb : BddAbove S := by
    refine ⟨g.r sHigh - f.r sLow,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hf.ordered hs hw hg hc hy
  have h : Aligned d f g (sSup S) := ⟨hf.valid,hg.valid,
    fun _ hy => le_csSup hb (mem_image_of_mem _ hy),hne⟩
  obtain ⟨a,ha,hm⟩ := h.min_offset
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := exists_lt_of_lt_csSup hi
    (show sSup S - a/100 < sSup S by linarith)
  refine ⟨y,hy,fun s hs' => ?_,fun s hs' => ?_,fun s hs' => ?_⟩
  · have hi' := hm s hs'
    unfold offset at hi'
    unfold Shape.vel
    linarith only [he,hi',ha]
  · have hh := h.low_ratio hs'
    have hl := hm _ low_band
    unfold offset at hh hl
    unfold Shape.vel
    linarith only [he,hh,hl,ha]
  have hh := h.high_ratio hf hg hs hw hc hs'
  have hl := hm _ high_band
  unfold offset at hh hl
  unfold Shape.vel
  linarith only [he,hh,hl,ha]

end Stationary
end PeriodicFronts
