module
public import Solutions.RadialMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The potential as a tail average of the divided primitive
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

theorem read_position (hf : Readout d k M f) (s : ℝ) (hx : x ∈ levels) :
    f.positionAt s x = x * radial f x + f.r s*x := by
  rw [Shape.positionAt,Reading.frozen_eq hf.regular (a := f.r) rfl hx,shapePosition,primitive_eq]

theorem coord_int (x : ℝ) : IntegrableOn (fun y : ℝ => y) (Ico x 1) :=
  continuous_id'.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem radial_tail (hf : Readout d k M f) (hx : x ∈ levels) :
    IntegrableOn (fun y => y*radial f y) (Ico x 1) ∧
      2*(∫ y in Ico x 1, y*radial f y) = B x * f.M x := by
  have hi : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  obtain ⟨_,hp,hr,_⟩ := hf.valid.frozen_at low_band
  have he : EqOn (fun y => y*radial f y)
      (fun y => frozenInverse f.u f.r sLow y - f.r sLow*y) (Ico x 1) := by
    intro y hy
    change _ = f.positionAt sLow y - _
    rw [read_position hf _ (hi hy),add_sub_cancel_right]
  have hj := (coord_int x).const_mul (f.r sLow)
  refine ⟨((hp.mono_set hi).sub hj).congr_fun he.symm measurableSet_Ico,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico he,integral_sub (hp.mono_set hi) hj,
    integral_const_mul,level_coord hx,Shape.M,abs_of_nonneg hx.1,potential,hr]
  have hb := B_pos (levels_open hx)
  field_simp

theorem tail_compare (hg : Readout d k M g) (hf : Readout d k M f)
    (he : ∀ y ∈ levels, radial g y - radial f y ≤ m + δ * wall y) (hx : x ∈ levels) :
    B x * (g.M x - f.M x - m) ≤ 2*δ*(∫ y in Ico x 1, y*wall y) := by
  obtain ⟨hg',eg⟩ := radial_tail hg hx
  obtain ⟨hf',ef⟩ := radial_tail hf hx
  have hi : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  have hm := (coord_int x).mul_const m
  have hw := wall_weight.mono_set hi
  have hu : (∫ y in Ico x 1, y*radial g y - y*radial f y - y*m) ≤
      ∫ y in Ico x 1, δ*(y*wall y) := by
    refine setIntegral_mono_on ((hg'.sub hf').sub hm) (hw.const_mul δ) measurableSet_Ico ?_
    intro y hy
    linarith only [mul_le_mul_of_nonneg_left (he y (hi hy)) (hi hy).1]
  have hh : IntegrableOn (fun y => y*radial g y - y*radial f y) (Ico x 1) := hg'.sub hf'
  rw [integral_sub hh hm,integral_sub hg' hf',integral_mul_const,level_coord hx,
    integral_const_mul] at hu
  linarith only [hu,eg,ef]

theorem constant_same (hg : Readout d k M g) (hf : Readout d k M f)
    (he : ∀ y ∈ levels, radial g y - radial f y = m) : SameShape g f := by
  have hh (x : ℝ) (hx : x ∈ levels) : g.M x - f.M x = m := by
    have hu := tail_compare hg hf (m := m) (δ := 0)
      (fun y hy => by rw [he y hy,zero_mul,add_zero]) hx
    have hl := tail_compare hf hg (m := -m) (δ := 0)
      (fun y hy => by linarith only [he y hy]) hx
    apply mul_left_cancel₀ (B_pos (levels_open hx)).ne'
    linarith only [hu,hl]
  apply hg.valid.same hf.valid
  intro x hx
  have h0 := hh 0 zero_level
  rw [M_origin,M_origin] at h0
  linarith only [hh x hx,h0]

end Radial

end PeriodicFronts
