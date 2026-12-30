module
public import Solutions.CenterCombine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite exterior charge for the difference of the two response coefficients
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def charge (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  outer d f w p x ^ 2 / (rim d f w x * B x)

def chargeSum (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  ∫ x in Ico (f.z sLow) 1, charge d f w p x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem outer_cont (p : ℝ) : ContinuousOn (outer d f w p) (Ico (f.z sLow) 1) :=
  (diffPrim_cont hn hf hw).sub
    (((survival_cont hn hf hw).mono (fun _ hx => level_interval (outer_mem hf hx))).mul
      continuousOn_const)

theorem outer_decay (p : ℝ) : ∃ C, 0 < C ∧ ∀ x ∈ Ico (f.z sLow) 1,
    |outer d f w p x| ≤ C*(1-x) := by
  obtain ⟨a,ha,hu⟩ := diffPrim_bound hn hf hw
  obtain ⟨b,hb,hv⟩ := survival_decay hn hf hw
  refine ⟨a+b*|full d f w p|,by positivity,fun x hx => ?_⟩
  rw [outer,add_mul,mul_right_comm b]
  refine (abs_sub _ _).trans (add_le_add (hu x hx) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hv _ (outer_mem hf hx)) (abs_nonneg _)

theorem charge_pos (p : ℝ) (hx : x ∈ Ico (f.z sLow) 1) : 0 ≤ charge d f w p x :=
  div_nonneg (sq_nonneg _) (CutCost.rim_pos hn hf hw hx).le

theorem charge_cont (p : ℝ) : ContinuousOn (charge d f w p) (Ico (f.z sLow) 1) :=
  ((outer_cont hn hf hw p).pow 2).div
    (((rim_cont hn hf hw).mono (fun _ hy => outer_mem hf hy)).mul B_cont.continuousOn)
    (fun _ hy => (CutCost.rim_pos hn hf hw hy).ne')

theorem charge_bound (hx : x ∈ Ico (f.z sLow) 1) (he : |outer d f w p x| ≤ C*(1-x)) :
    charge d f w p x ≤ C^2 / ratio d (f.z sLow) := by
  have hh := outer_mem hf hx
  have hv : ratio d (f.z sLow) * (1-x)^2 ≤ rim d f w x * B x := by
    rw [ratio,Green.B_split]
    have hc := mul_le_mul (rim_lower hn hf hw hx)
      (show 1+f.z sLow ≤ 1+x by linarith only [hx.1])
      (add_nonneg zero_le_one (hf.level low_band).1) (rim_mem hn hf hw hh).1.le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc
      (sub_nonneg.mpr hx.2.le) |>.trans_eq (by ring))
  rw [charge,div_le_div_iff₀ (CutCost.rim_pos hn hf hw hx)
    (ratio_pos hn (hf.level low_band))]
  have hd := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hd
  exact (mul_le_mul_of_nonneg_right hd (ratio_pos hn (hf.level low_band)).le).trans
    ((show _ = C^2 * (ratio d (f.z sLow) * (1-x)^2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))

theorem charge_int (p : ℝ) : IntegrableOn (charge d f w p) (Ico (f.z sLow) 1) := by
  obtain ⟨C,_,h⟩ := outer_decay hn hf hw p
  refine bounded_int (C := C^2 / ratio d (f.z sLow)) (charge_cont hn hf hw p) (fun x hx => ?_)
  rw [abs_of_nonneg (charge_pos hn hf hw p hx)]
  exact charge_bound hn hf hw hx (h _ hx)

end CenterLaw

end PeriodicFronts
