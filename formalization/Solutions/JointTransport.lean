module
public import Solutions.JointBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pointwise price of a pressure increment at any reference pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def charge (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  low f x + ShiftMode.takeUp f w x p (press f w x) * Sweep.reach f

def transport (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  (press f w x-p) * charge f w p x

def traffic (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  |press f w x-p| * charge f w p x

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem charge_bounds (hp : 0 < p) (hx : x ∈ levels) :
    charge f w p x ∈ Icc (low f x) (low f x + 52191/100000 * Sweep.reach f) := by
  have he := ShiftMode.take_bounds hf hw hx hp (press_pos hf hw hx)
  exact ⟨le_add_of_nonneg_right (mul_nonneg he.1 (Sweep.reach_pos hf).le),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right he.2 (Sweep.reach_pos hf).le)⟩

theorem charge_pos (hp : 0 < p) (hx : x ∈ levels) :
    0 < charge f w p x := (CenterLaw.low_pos hf hx).trans_le (charge_bounds hf hw hp hx).1

theorem charge_secant (hp : 0 < p) (hx : x ∈ levels) :
    transport f w p x = p * (velocity f w x p - low f x) := by
  have he := ShiftMode.take_eq hf hw hx hp (press_pos hf hw hx)
  rw [recover_low hf hw hx] at he
  rw [transport,charge,mul_add,← mul_assoc,he]
  ring

theorem traffic_eq (hp : 0 < p) (hx : x ∈ levels) :
    traffic f w p x = |transport f w p x| := by
  rw [traffic,transport,abs_mul,abs_of_pos (charge_pos hf hw hp hx)]

theorem transport_int (hp : 0 < p) (hz : z ∈ levels) :
    IntegrableOn (transport f w p) (Ico 0 z) := by
  apply (((vel_int hf hw hp hz).sub (low_short hf hz)).const_mul p).congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact (charge_secant hf hw hp (short hz hx)).symm

theorem transport_total (hp : 0 < p) :
    (∫ x in Ico 0 (f.z sLow), transport f w p x) =
      p * (content f w p (f.z sLow) - scaledMass d) := by
  have hz := hf.level low_band
  rw [content_pos_side _ _ _ hz.1,← actual_inside hf,
    ← integral_sub (vel_int hf hw hp hz) (low_short hf hz),← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx => charge_secant hf hw hp (short hz hx)

end JointMass

end PeriodicFronts
