module
public import Solutions.PowerHardyJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal comparison with the positive part of the normalized pressure drop
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {e : ℝ}

def drop (f : Shape) (w : ℝ → ℝ) (e p x : ℝ) := (p-press f w x)/(p-e)

def charge (f : Shape) (w : ℝ → ℝ) (e p q x : ℝ) :=
  ((1+f.z sLow)*e/(p-e)) * (p*((1-x)*low f x) - q*((1-x)*velocity f w x q))

theorem drop_le (hp : e < p) (hx : e ≤ press f w x) :
    drop f w e p x ≤ 1 := by
  rw [drop,div_le_iff₀ (sub_pos.mpr hp),one_mul]
  exact sub_le_sub_left hx _

theorem drop_eq (he : 0 < e) (hp : e < p) (x : ℝ) :
    p/e-(p/e-1)*drop f w e p x = press f w x/e := by
  have ht := sub_pos.mpr hp
  rw [drop]
  field_simp
  ring

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem pressure (hx : x ∈ levels) (hq : 0 < q) (hqp : q ≤ p) :
    B x * (press f w x * (p*low f x - q*velocity f w x q)) ≤ max (p-press f w x) 0 := by
  have hb := (B_pos (levels_open hx)).le
  have hp := hq.trans_le hqp
  have hh := press_pos hf hw hx
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left
    (CutCost.scaled_anti hf hw hx hq hqp) (p*low f x)) hh.le
  refine (mul_le_mul_of_nonneg_left h₁ hb).trans ?_
  rw [← mul_sub,← recover_low hf hw hx,mul_left_comm,mul_left_comm (B x)]
  rcases le_total (press f w x) p with h|h
  · refine le_trans ?_ (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (CutCost.velocity_secant hf hw hx hh h) hp.le) hh.le).trans_eq ?_
    field_simp
  have ht := (velocity_anti hf hw (levels_open hx)).antitoneOn hp hh h
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos hh.le
    (mul_nonpos_of_nonneg_of_nonpos hp.le
      (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr ht)))) (le_max_right _ _)

theorem charge_bound (hx : x ∈ Ico (f.z sLow) 1) (hq : 0 < q) (hqp : q ≤ p)
    (he : 0 < e) (hp : e < p) :
    (p/e-(p/e-1)*drop f w e p x)*charge f w e p q x ≤ max (drop f w e p x) 0 := by
  have hi := pressure hf hw (outer_mem hf hx) hq hqp
  have hb' : (1-x)*(1+f.z sLow) ≤ B x := by
    rw [Green.B_split]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1) (sub_nonneg.mpr hx.2.le)
  have hd := sub_pos.mpr hp
  rw [drop_eq he hp,charge,drop,← zero_div (p-e),max_div_div_right hd.le]
  apply (le_div_iff₀ hd).mpr
  rw [show press f w x/e * ((1+f.z sLow)*e/(p-e) *
    (p*((1-x)*low f x)-q*((1-x)*velocity f w x q))) * (p-e) =
    (1-x)*(1+f.z sLow)*(press f w x*(p*low f x-q*velocity f w x q)) by field_simp]
  rcases le_total 0 (press f w x*(p*low f x-q*velocity f w x q)) with h|h
  · exact (mul_le_mul_of_nonneg_right hb' h).trans hi
  refine (mul_nonpos_of_nonneg_of_nonpos ?_ h).trans (le_max_right _ _)
  exact mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg zero_le_one (hf.level low_band).1)

end PowerHardy

end PeriodicFronts
