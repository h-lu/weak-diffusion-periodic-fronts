module
public import Solutions.GreenDomain
public import Solutions.ShapeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform growth of the potential on entire averaged trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

open Green

theorem read_source (h : Readout d k M f) (hs : s ∈ band) :
    Source (f.vel s) M := by
  have he := h.read s hs
  refine ⟨he.M_pos,(he.tail_mass h.regular zero_level).1,fun x hx => ?_⟩
  have hb := B_pos (levels_open hx)
  have hv : 0 < f.vel s x := he.pos.trans_le (he.lower hx)
  rw [abs_of_pos hv]
  refine le_of_mul_le_mul_left ?_ hb
  refine (he.slope x hx).2.trans ?_
  rw [mul_left_comm]
  have hr : B x * B x ^ (-(5:ℝ)/4) = B x ^ (-(1:ℝ)/4) := by
    calc
      _ = B x ^ ((1:ℝ) + -(5:ℝ)/4) := by rw [rpow_add hb,rpow_one]
      _ = _ := by norm_num
  rw [hr]
  exact le_mul_of_one_le_right he.M_pos.le
    (one_le_rpow_of_pos_of_le_one_of_nonpos hb (B_le_one _) (by norm_num))

theorem read_value (h : Readout d k M f) (hs : s ∈ band) (hx : x ∈ levels) :
    B x * (f.M x + f.r s) = value (f.vel s) x := by
  have ho := levels_open hx
  have he := h.read s hs
  have hp : prior (f.vel s) x = shapePosition f.u (f.r s) x :=
    Reading.frozen_eq h.regular (a := f.r) (s := s) rfl hx
  have ha : 2 * after (f.vel s) x =
      shapeCost f.u (f.r s) x - 2*(1-x)*shapePosition f.u (f.r s) x :=
    (he.tail_mass h.regular hx).2
  rw [h.profile ho,← shapeCost_eq _ _ ho,value,hp]
  linarith only [ha]

theorem read_growth (h : Readout d k M f) (hx : x ∈ levels) :
    |f.M x| ≤ 12*M*size x := by
  have he := h.read sLow low_band
  have hb := B_pos (levels_open hx)
  have hs := size_pos hx
  have hu : |f.M x + f.r sLow| ≤ 11*M*size x := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hx.2)
    refine (mul_le_mul_of_nonneg_right (B_lower hx) (abs_nonneg _)).trans ?_
    rw [← abs_of_pos hb,← abs_mul,read_value h low_band hx]
    exact (read_source h low_band).value_le hx
  have hr := he.radius.2.trans (le_mul_of_one_le_right he.M_pos.le (size_one hx))
  rw [← add_sub_cancel_right (f.M x) (f.r sLow)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg he.radius.1]
  linarith only [hu,hr]

/-- The constants here belong to one entire limit, independent of time and
level. The two limits being compared may have different constants. -/
structure Bounds (d k M : ℝ) (G : ℝ → Shape) : Prop where
  pos : 0 < k
  upper : 0 < M
  valid : ∀ t, (G t).Valid d
  slope : ∀ t, ∀ s ∈ band, ∀ x ∈ levels, B x * (G t).vel s x ∈ Icc k M
  growth : ∀ t, ∀ x ∈ levels, |(G t).M x| ≤ 12*M*size x

theorem bounds_of_occurs (hs : floorS d < sLow) (ho : Occurs d G) :
    ∃ k M, Bounds d k M G := by
  obtain ⟨_,_,k,M,H,hh,he⟩ := ho.extract hs
  have hu := (hh.readout 0).read _ low_band
  refine ⟨k,M,hu.pos,hu.M_pos,ho.1,?_,?_⟩
  · intro t s hb x hx
    rw [Shape.vel,← (he t).2.1 hx,← (he t).2.2.1 hb]
    exact ((hh.readout t).read _ hb).slope x hx
  intro t x hx
  rw [← (he t).1 hx]
  exact read_growth (hh.readout t) hx

end Entire

end PeriodicFronts
