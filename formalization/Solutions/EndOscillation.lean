module
public import Solutions.EndLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common pressure bound across the projected interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Stationary TraceCost

theorem ceiling_le_one (f : Shape) : ceiling f ≤ 1 :=
  (min_le_left _ _).trans (by norm_num)

theorem response_le (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ (TrialFlow.trial d f w).Ni :=
  (response_ceiling hn hf hw hr hp hy).trans
    (mul_le_of_le_one_left (Ni_nonneg _ _ _) (ceiling_le_one f))

theorem pressure_step (hf : f.Valid d) (hr : Regular f w) (ha : 0 ≤ a)
    (hb : b ≤ f.z sLow) (hab : a ≤ b) :
    |press f w b - press f w a| ≤
      √(distance (f.z sLow)) * (TrialFlow.trial d f w).Ni := by
  have hz := hf.level low_band
  have hu := shorter hz ⟨ha,hab.trans hb⟩
  have hv := shorter hz ⟨ha.trans hab,hb⟩
  have he := field_segment hf hr ha hb hab
  rw [field_eq _ _ hv,field_eq _ _ hu,dev,dev,sub_sub_sub_cancel_right] at he
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (Ni_nonneg _ _ _))
  rw [sq_abs,mul_pow,sq_sqrt (Reset.distance_nonneg hz),mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (Reset.distance_nonneg hu)).trans
    (Reset.distance_inc.monotoneOn hv hz hb)) (sq_nonneg _))

theorem projection_step (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hy : y ∈ Icc 0 (f.z sLow)) :
    |press f w y - project d f w| ≤
      √(distance (f.z sLow)) * (TrialFlow.trial d f w).Ni := by
  obtain ⟨x,hx,he⟩ := (project_spec (d := d) hf hw).1
  rw [← he]
  rcases le_total x y with h|h
  · exact pressure_step hf hr hx.1 hy.2 h
  rw [abs_sub_comm]
  exact pressure_step hf hr hy.1 hx.2 h

end EndGap

end PeriodicFronts
