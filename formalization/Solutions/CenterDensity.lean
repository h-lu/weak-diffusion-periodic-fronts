module
public import Solutions.CenterSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The positive bounded density for the varying exterior cutoff
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def density (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  (TrialFlow.trial d f w).factor x (center d f w) * speedAt d f w x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem speed_cont : ContinuousOn (speedAt d f w) levels := by
  have hv : ContinuousOn (comparison d f w) levels := vel_cont hf hw (center_pos hn hf hw)
  have ha := constant_curve hf hw
  have hb : ContinuousOn (fun x : ℝ × ℝ => recip f 1 (low f x.1) x.2) (levels ×ˢ band) :=
    ha.reciprocal (L := fun _ => 0) continuousOn_const continuousOn_const (low_cont hf)
      (fun _ _ => zero_le_one) (fun _ hx => low_pos hf hx)
  have hc : ContinuousOn (fun x : ℝ × ℝ => recip f 1 (comparison d f w x.1) x.2)
      (levels ×ˢ band) :=
    ha.reciprocal (L := fun _ => 0) continuousOn_const continuousOn_const hv
      (fun _ _ => zero_le_one) (fun _ hx => comparison_pos hf hw hn hx)
  have hm := ha.averaged (L := fun _ => 0) (F := fun x => recip f 1 (comparison d f w x))
    continuousOn_const hc
  have hp := ha.averaged (L := fun _ => 0) (F := fun x => pair f (low f x) (comparison d f w x))
    continuousOn_const (hb.mul hc)
  exact hm.div hp (fun _ hx => (product_pos hf hw (low_pos hf hx) (comparison_pos hf hw hn hx)).ne')

theorem density_cont : ContinuousOn (density d f w) levels :=
  (factor_cont hn hf hw continuousOn_id continuousOn_const (fun _ hx => hx)
    (fun _ _ => center_pos hn hf hw)).mul (speed_cont hn hf hw)

theorem density_pos (hx : x ∈ levels) : 0 < density d f w x :=
  mul_pos (factor_bounds hn hf hw (center_pos hn hf hw) hx).1
    ((low_pos hf hx).trans_le (speed_bounds hf hw hn hx).1)

theorem density_bound (ha : 0 < a) (hl : ∀ x ∈ levels, a ≤ press f w x)
    (hc : a ≤ center d f w) (hx : x ∈ levels) :
    density d f w x ≤ bound d a + disp f sHigh := by
  have hp := center_pos hn hf hw
  have he := factor_bounds hn hf hw hp hx
  refine (mul_le_mul_of_nonneg_left (speed_bounds hf hw hn hx).2 he.1.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (disp_pos hf).le he.2)
  rw [factor_eq hn hf hw hp hx,div_mul_eq_mul_div]
  exact div_le_div₀ (one_div_pos.mpr ha).le (low_weight hf hw ha hl hx).2 (floor_pos hn ha)
    (span_lower hn hf hw ha hl hc hx.2.le)

theorem density_bounded : ∃ C, 0 < C ∧ ∀ x ∈ levels, |density d f w x| ≤ C := by
  obtain ⟨a,b,ha,_,h⟩ := bracket hf hw
  have hl := lt_min ha (center_pos hn hf hw)
  refine ⟨_,add_pos (bound_pos hn hl) (disp_pos hf),fun x hx => ?_⟩
  rw [abs_of_pos (density_pos hn hf hw hx)]
  exact density_bound hn hf hw hl (fun _ he => (min_le_left _ _).trans (h _ he).1)
    (min_le_right _ _) hx

theorem density_int : IntegrableOn (density d f w) levels := by
  obtain ⟨_,_,h⟩ := density_bounded hn hf hw
  exact bounded_int (density_cont hn hf hw) h

end CenterLaw

end PeriodicFronts
