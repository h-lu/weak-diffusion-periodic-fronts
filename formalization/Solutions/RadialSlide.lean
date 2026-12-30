module
public import Solutions.RadialAllowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Realization of both finite translations from peaks of the divided primitive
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

/-- Each signed contact admits a shift bounded independently of its radius.
Clipping the shift forces the displacement at the high end to be at least one. -/
structure Slide (k M δ : ℝ) (g f : Shape) (x m : ℝ) : Prop where
  peak : Peak δ g f x
  upper : Upper g f m
  bound : |m| ≤ shiftCap k M
  margin : m ≤ below δ g f x + δ*allowance k
  large : below δ g f x ≤ m ∨ 1 ≤ offset g f m sHigh

theorem cap_offset (hg : Readout d k M g) (hf : Readout d k M f) (hs : s ∈ band) :
    1 ≤ offset g f (shiftCap k M) s := by
  have hr := hg.read _ hs
  unfold offset
  linarith only [shiftCap_large hr.pos hr.M_pos,hr.radius.1,(hf.read _ hs).radius.2]

theorem Peak.slide (p : Peak δ g f x) (hg : Readout d k M g) (hf : Readout d k M f)
    (hδ : 0 < δ) : ∃ m, Slide k M δ g f x m := by
  let a := below δ g f x + δ*allowance k
  let m := min a (shiftCap k M)
  have hr := hg.read _ low_band
  have he (y : ℝ) (hy : y ∈ levels) : radial g y - radial f y ≤ below δ g f x + δ*wall y :=
    sub_le_iff_le_add.mp (p.bound y hy)
  have hu : Upper g f m := by
    constructor
    · intro s hs
      rw [offset,sub_nonneg,← sub_le_iff_le_add,le_min_iff]
      have ha : 0 ≤ offset g f a s := offset_of_tail hg hf hδ he hs
      have hb := cap_offset hg hf hs
      unfold offset at ha hb
      constructor <;> linarith only [ha,hb]
    intro s hs z hz
    have hz' : z ∈ levels ∧ k ≤ B z := by
      rcases hz with rfl|rfl
      · exact ⟨(hg.read _ hs).level,(hg.read _ hs).cut⟩
      exact ⟨(hf.read _ hs).level,(hf.read _ hs).cut⟩
    have hh : radial g z - radial f z ≤ m := by
      apply le_min
      · exact (he _ hz'.1).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (wall_at hr.pos hz'.1 hz'.2) hδ.le))
      have hb := div_le_div_of_nonneg_left hr.M_pos.le hr.pos hz'.2
      have h₁ := (radial_local hg hz'.1).trans hb
      have h₂ := (radial_local hf hz'.1).trans hb
      unfold shiftCap
      linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,hr.M_pos]
    rw [read_position hg _ hz'.1,read_position hf _ hz'.1,offset]
    linarith only [mul_le_mul_of_nonneg_left hh hz'.1.1]
  refine ⟨m,p,hu,abs_le.mpr ⟨?_,min_le_right _ _⟩,min_le_left _ _,?_⟩
  · have h0 := hu.offset_nn sLow low_band
    unfold offset at h0
    linarith only [h0,shiftCap_large hr.pos hr.M_pos,hr.radius.2,(hf.read _ low_band).radius.1]
  rcases le_total a (shiftCap k M) with ha|ha
  · left
    rw [show m = a from min_eq_left ha]
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (zero_le_one.trans (allowance_one hr.pos)))
  right
  rw [show m = shiftCap k M from min_eq_right ha]
  exact cap_offset hg hf high_band

theorem Slide.separate (p : Slide k M δ g f x m) (q : Slide k M δ f g y l)
    (hη : η ≤ 1) (he : 2*η ≤ below δ g f x + below δ f g y) :
    η ≤ offset g f m sHigh ∨ η ≤ offset f g l sHigh := by
  rcases p.large with hp|hp
  · rcases q.large with hq|hq
    · unfold offset
      by_contra! hn
      linarith only [hn.1,hn.2,hp,hq,he]
    exact Or.inr (hη.trans hq)
  exact Or.inl (hη.trans hp)

end Radial

end PeriodicFronts
