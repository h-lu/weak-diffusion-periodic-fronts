module
public import Solutions.CutResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mean values on the two oriented pressure intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem second_mean :
    ∃ p ∈ uIcc (project d f w) (press f w (f.z sLow)), 0 < p ∧
      (TrialFlow.trial d f w).second =
        (press f w (f.z sLow) - project d f w) * change d f w p (f.z sLow) := by
  have hz := hf.level low_band
  have hc : ContinuousOn (fun p => change d f w p (f.z sLow)) (Ioi 0) :=
    (primitive_p hf hw hn (right_mem_Icc.mpr hz.2.le)).sub
      (primitive_p hf hw hn (left_mem_Icc.mpr hz.2.le))
  obtain ⟨p,hp,he⟩ := pressure_mean hc (project_pos hf hw) (press_pos hf hw hz)
  exact ⟨p,hp,pos_interval (project_pos hf hw) (press_pos hf hw hz) hp,he⟩

theorem third_mean :
    ∃ p ∈ uIcc (center d f w) (project d f w), 0 < p ∧
      (TrialFlow.trial d f w).third = (project d f w - center d f w) *
        (TrialFlow.trial d f w).primitive p 1 := by
  have hc := primitive_p hf hw hn (right_mem_Icc.mpr (hf.level low_band).2.le)
  obtain ⟨p,hp,he⟩ := pressure_mean hc (center_pos hn hf hw) (project_pos hf hw)
  exact ⟨p,hp,pos_interval (center_pos hn hf hw) (project_pos hf hw) hp,he⟩

variable (hr : Regular f w)
include hr

theorem third_cost :
    ∃ p ∈ uIcc (center d f w) (project d f w), 0 < p ∧
      |(TrialFlow.trial d f w).third| ≤ |project d f w - center d f w| *
        ((1-widthEnd d f w p/2) * (ceiling f * (TrialFlow.trial d f w).Ni)) := by
  obtain ⟨p,hp,h₀,he⟩ := third_mean hn hf hw
  refine ⟨p,hp,h₀,?_⟩
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (full_cost hn hf hw hr h₀) (abs_nonneg _)

theorem third_abs :
    |(TrialFlow.trial d f w).third| ≤ |project d f w - center d f w| *
      (ceiling f * (TrialFlow.trial d f w).Ni) := by
  obtain ⟨p,_,h₀,he⟩ := third_cost hn hf hw hr
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mul_nonneg (ceiling_nonneg _) (Ni_nonneg _ _ _))
      (sub_le_self _ (half_pos (end_mem hn hf hw h₀).1).le)) (abs_nonneg _))

omit hn hw in
theorem project_dev (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w) :
    |press f w (f.z sLow) - project d f w| ≤
      √(diag (f.z sLow) x) * (TrialFlow.trial d f w).Ni := by
  have hi := eval_square (regularity hr) (hf.level low_band) (field_end hf _) hx
  rw [interior hf hr,field_eq _ _ (shorter (hf.level low_band) hx),dev,he] at hi
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (Ni_nonneg _ _ _))
  rw [sq_abs,mul_pow,sq_sqrt (diag_nonneg (hf.level low_band) _),mul_comm,sub_sq_comm]
  exact hi

theorem second_cost (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w) :
    ∃ p ∈ uIcc (project d f w) (press f w (f.z sLow)), 0 < p ∧
      |(TrialFlow.trial d f w).second| ≤
        (√(diag (f.z sLow) x) * ceiling f * totalChange d f w p (f.z sLow)) *
          (TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨p,hp,h₀,h⟩ := second_mean hn hf hw
  refine ⟨p,hp,h₀,?_⟩
  rw [h,abs_mul]
  exact (mul_le_mul (project_dev hf hr hx he)
    (change_bound hn hf hw hr h₀ (left_mem_Icc.mpr (hf.level low_band).2.le))
    (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (Ni_nonneg _ _ _))).trans_eq (by ring)

end CutCost

end PeriodicFronts
