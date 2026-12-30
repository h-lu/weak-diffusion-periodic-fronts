module
public import Solutions.ShiftPathIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The interior weight evaluated at the observed pressure at the crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def drive (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  CenterLaw.base f w * (velocity f w x (CenterLaw.base f w) - low f x)

def load (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  low f x + takeUp f w x (CenterLaw.base f w) (press f w x) * Sweep.reach f

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem drive_eq (hx : x ∈ levels) : drive f w x = dev f w x * load f w x := by
  have ht := take_eq hf hw hx (CenterLaw.base_pos hf hw) (press_pos hf hw hx)
  rw [recover_low hf hw hx,show press f w x - CenterLaw.base f w = dev f w x from rfl] at ht
  rw [drive,load,mul_add,← mul_assoc,ht,show dev f w x = press f w x - CenterLaw.base f w from rfl]
  ring

theorem load_bounds (hx : x ∈ levels) :
    load f w x ∈ Icc (low f x) (low f x + 52191/100000 * Sweep.reach f) := by
  have hi := take_bounds hf hw hx (CenterLaw.base_pos hf hw) (press_pos hf hw hx)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hi.1 (reach_pos hf).le),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hi.2 (reach_pos hf).le)⟩

theorem drive_int : IntegrableOn (drive f w) (Ico 0 (f.z sLow)) :=
  ((vel_int hf hw (CenterLaw.base_pos hf hw) (hf.level low_band)).sub
    (low_short hf (hf.level low_band))).const_mul _

include hn

theorem drive_integral :
    (∫ x in Ico 0 (f.z sLow), drive f w x) =
      CenterLaw.base f w * optValue d f w (CenterLaw.base f w) (f.z sLow) := by
  have hz := hf.level low_band
  rw [opt_integral hn hf hw (CenterLaw.base_pos hf hw) (level_interval hz),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico (fun x hx => ?_)
  have he : (TrialFlow.trial d f w).factor x (CenterLaw.base f w) = 1 := if_pos hx.2.le
  rw [integrand,he,one_mul]
  rfl

end ShiftMode

end PeriodicFronts
