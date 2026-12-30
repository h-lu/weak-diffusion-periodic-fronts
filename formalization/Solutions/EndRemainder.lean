module
public import Solutions.EndOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The interface term and exterior term in a small gap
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem second :
    let b := TrialFlow.trial d f w
    |b.second| ≤ √(distance (f.z sLow)) * capLength d * b.Ni^2 := by
  obtain ⟨p,_,hp,he⟩ := CutCost.second_mean hn hf hw
  have hz := hf.level low_band
  have hi := projection_step hf hw hr (right_mem_Icc.mpr hz.1)
  have hj := CutCost.change_bound hn hf hw hr hp (left_mem_Icc.mpr hz.2.le)
  have hc := (cap_spec hn).1.1
  have ht := Ni_nonneg d f w
  have hu := ceiling_nonneg f
  have ha := (CutCost.cost_edge hn hf hw hp).trans
    (max_le (cap_exterior hn hf) (show capLength d/2 ≤ capLength d by linarith only [hc]))
  have hh := hj.trans ((mul_le_mul_of_nonneg_right ha (mul_nonneg hu ht)).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht (ceiling_le_one f)) hc.le))
  dsimp only
  rw [he,abs_mul]
  exact (mul_le_mul hi hh (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) ht)).trans_eq (by ring)

omit hf hr in
theorem fourth (hg : gap d ≤ 1/2) (ho : Occurs d G) (t : ℝ) :
    let b := TrialFlow.trial d (G t) w
    |b.fourth| ≤ √(4*spread*capLength d) * b.Ni * b.No := by
  have h := CutCost.fourth_abs hn (ho.1 t) hw (occurs_regular ho hn.low hw t)
  have hh := le_sqrt_of_sq_le (realized_tail hn hw hg ho t)
  have hc := mul_le_of_le_one_left (CutCost.tailNorm_nonneg d (G t) w) (ceiling_le_one (G t))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc.trans hh)
    (Ni_nonneg _ _ _)) (CutCost.No_nonneg _ _ _))

omit hn hw hf hr in
theorem remainder (h : Recur.Peak d w G) (hg : gap d ≤ 1/2) :
    let b := TrialFlow.trial d (G 0) w
    |b.second| ≤ √(distance ((G 0).z sLow)) * capLength d * b.Ni^2 ∧
    |b.fourth| ≤ √(4*spread*capLength d) * b.Ni * b.No :=
  ⟨second h.near (h.occurs.1 0) h.speed (occurs_regular h.occurs h.near.low h.speed 0),
    fourth h.near h.speed hg h.occurs 0⟩

end EndGap

end PeriodicFronts
