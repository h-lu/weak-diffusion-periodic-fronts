module
public import Solutions.UpperCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Both upper pressure estimates at any realized time in the near range
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem projection (hr : Regular f w) (hC : 0 < C)
    (ht : ∀ y ∈ levels, 1/C ≤ press f w y) (h : center d f w < project d f w) :
    criterion d f w C (project d f w) (JointMass.cost d f w) := by
  have hu := CutCost.project_above hf hw h (right_mem_Icc.mpr (hf.level low_band).1)
  refine criterion_of_loss hn hf hw hr (project_pos hf hw) le_rfl hu hC ht
    (JointMass.cost_nonneg hn hf hw) ?_
  rw [loss,← mul_sub]
  exact JointMass.above hn hf hw h

theorem base (hr : Regular f w) (hC : 0 < C)
    (ht : ∀ y ∈ levels, 1/C ≤ press f w y) (h : center d f w < project d f w) :
    criterion d f w C (press f w (f.z sLow)) (JointMass.total d f w) := by
  have hu := CutCost.project_above hf hw h (right_mem_Icc.mpr (hf.level low_band).1)
  have hi : 0 ≤ JointMass.total d f w :=
    add_nonneg (JointMass.cost_nonneg hn hf hw) (mul_nonneg hn.1.le (abs_nonneg _))
  refine criterion_of_loss hn hf hw hr (project_pos hf hw) hu le_rfl hC ht hi ?_
  rw [loss,JointMass.total,JointMass.increment,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [JointMass.above hn hf hw h]

omit hf in
theorem observed (ho : Occurs d G) (t : ℝ)
    (h : center d (G t) w < project d (G t) w) :
    let g := G t
    criterion d g w (Ceiling.scaled d) (project d g w) (JointMass.cost d g w) ∧
    criterion d g w (Ceiling.scaled d) (press g w (g.z sLow)) (JointMass.total d g w) := by
  have hr := occurs_regular ho hn.low hw t
  have ht : ∀ x ∈ levels, 1/Ceiling.scaled d ≤ press (G t) w x :=
    fun _ hx => (Ceiling.scaled_pressure ho hn.low hw t hx).le
  exact ⟨projection hn (ho.1 t) hw hr (Ceiling.scaled_pos hn.low) ht h,
    base hn (ho.1 t) hw hr (Ceiling.scaled_pos hn.low) ht h⟩

omit hn hf hw in
theorem peak (h : Recur.Peak d w G) (hp : center d (G 0) w < project d (G 0) w) :
    let g := G 0
    criterion d g w (Ceiling.scaled d) (project d g w) (JointMass.cost d g w) ∧
    criterion d g w (Ceiling.scaled d) (press g w (g.z sLow)) (JointMass.total d g w) :=
  observed h.near h.speed h.occurs 0 hp

end UpperPrice

end PeriodicFronts
