module
public import Solutions.CeilingUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two ends of the observation band for every realized limiting shape
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def bound (d : ℝ) := 4*cap d/3

theorem bound_pos (hs : floorS d < sLow) : 0 < bound d :=
  div_pos (mul_pos (by norm_num) (cap_pos hs)) (by norm_num)

theorem span_floor (hf : f.Valid d) : width ≤ Radial.span f :=
  (hf.shift_bounds low_band high_band).2.trans
    (mul_le_of_le_one_left (span_pos hf).le (B_le_one _))

variable (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w)
include ho hl hw

theorem height_cap (t : ℝ) (hx : x ∈ levels) :
    B x * ((G t).u x + cap d) ≤ bound d := by
  obtain ⟨_,_,_,_,_,h,he⟩ := ho.extract hl
  rw [← (he t).2.1 hx]
  exact uniform h hl hw t (levels_open hx)

theorem velocity (t : ℝ) (hs : s ∈ band) (hx : x ∈ levels) :
    B x * (G t).vel s x ≤ bound d :=
  (mul_le_mul_of_nonneg_left (add_le_add_right (r_cap (ho.1 t) hs) _)
    (B_pos (levels_open hx)).le).trans (height_cap ho hl hw t hx)

theorem pressure (t : ℝ) (hx : x ∈ levels) :
    1 / bound d < (G t).mean w x := by
  have hp := mul_pos (B_pos (levels_open hx)) ((ho.1 t).vel_pos high_band hx)
  exact (one_div_le_one_div_of_le hp (velocity ho hl hw t high_band hx)).trans_lt
    ((ho.1 t).mean_inside hw hx).1

theorem low_velocity (t : ℝ) (hx : x ∈ levels) :
    B x * ((G t).vel sLow x + width) ≤ bound d := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (B_pos (levels_open hx)).le)
    (velocity ho hl hw t high_band hx)
  have hh := span_floor (ho.1 t)
  unfold Radial.span at hh
  unfold Shape.vel
  linarith only [hh]

theorem low_weighted (t : ℝ) (hx : x ∈ levels) :
    (1-x)*(G t).vel sLow x ≤ bound d * (1/(1+x)) - (1-x)*width := by
  have hv := low_velocity ho hl hw t hx
  rw [Green.B_split] at hv
  rw [← mul_div_assoc,mul_one,le_sub_iff_add_le,
    le_div_iff₀ (by linarith only [hx.1] : 0 < 1+x)]
  linarith only [hv]

end Ceiling

end PeriodicFronts
