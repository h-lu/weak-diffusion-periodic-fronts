module
public import Solutions.UpperReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The upper projection and the transformed exterior pressure variation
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

def offset (f : Shape) (w : ℝ → ℝ) (b p x : ℝ) :=
  change b p (press f w (f.z sLow)) (press f w x)

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem scaled_point (hx : x ∈ levels) (hq : 0 < q) (hqp : q ≤ p)
    (hl : p ≤ press f w (f.z sLow)) (hb : 0 ≤ b)
    (hC : 0 < C) (ht : 1/C ≤ press f w x) :
    B x * (p * (p*low f x - q*velocity f w x q)) ≤
      cost C b p (offset f w b p x) := by
  have hp := hq.trans_le hqp
  have hh := press_pos hf hw hx
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left
    (CutCost.scaled_anti hf hw hx hq hqp) (p*low f x)) hp.le
  refine (mul_le_mul_of_nonneg_left h₁ (B_pos (levels_open hx)).le).trans ?_
  rw [← mul_sub,← mul_assoc p p,← sq,mul_left_comm,← recover_low hf hw hx]
  rcases le_total (press f w x) p with h|h
  · exact (mul_le_mul_of_nonneg_left (CutCost.velocity_secant hf hw hx hh h)
      (sq_nonneg _)).trans (reciprocal hC hb hp ht h hl)
  have he := (velocity_anti hf hw (levels_open hx)).antitoneOn hp hh h
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (B_pos (levels_open hx)).le (sub_nonpos.mpr he))).trans
    (change_cost_nonneg hC hb hp _)

theorem point (hx : x ∈ Ico (f.z sLow) 1) (hq : 0 < q) (hqp : q ≤ p)
    (hl : p ≤ press f w (f.z sLow)) (hb : 0 ≤ b)
    (hC : 0 < C) (ht : 1/C ≤ press f w x) :
    (1+f.z sLow)*p * (p*((1-x)*low f x) - q*((1-x)*velocity f w x q)) ≤
      cost C b p (offset f w b p x) := by
  have hi := scaled_point hf hw (outer_mem hf hx) hq hqp hl hb hC ht
  have hb' : (1-x)*(1+f.z sLow) ≤ B x := by
    rw [Green.B_split]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1) (sub_nonneg.mpr hx.2.le)
  rw [show (1+f.z sLow)*p * (p*((1-x)*low f x) - q*((1-x)*velocity f w x q)) =
    (1-x)*(1+f.z sLow)*(p*(p*low f x-q*velocity f w x q)) by ring]
  rcases le_total 0 (p*(p*low f x-q*velocity f w x q)) with h|h
  · exact (mul_le_mul_of_nonneg_right hb' h).trans hi
  refine (mul_nonpos_of_nonneg_of_nonpos ?_ h).trans
    (change_cost_nonneg hC hb (hq.trans_le hqp) _)
  exact mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg zero_le_one (hf.level low_band).1)

end UpperPrice

end PeriodicFronts
