module
public import Solutions.TrialInnerAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Inner dissipation and the first three signed contributions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem inner_identity (hi : IntegrableOn (restSpeed d f w (press f w)) levels) :
    edgeRate d f w (center d f w) (press f w 0) +
      (∫ y in Ico 0 (f.z sLow), restSpeed d f w (press f w) y) =
        (trial d f w).first + (trial d f w).second + (trial d f w).third -
          (trial d f w).Ni ^ 2 / 2 := by
  have hz := hf.level low_band
  have h₁ := hi.mono_set (short hz)
  have h₂ : IntegrableOn (firstRow d f w) (Ico 0 (f.z sLow)) := first_int hf hw
  have h₃ := (hr.inside_int hf hw).div_const (2:ℝ)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    (interior_cont hn hf hw) (fun _ hy => interior_deriv hn hf hw hr hy)
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hz.1).mpr ((h₁.sub h₂).add h₃))
  rw [intervalIntegral.integral_of_le hz.1,← integral_Ico_eq_integral_Ioc,
    interior_end hn hf hw,interior_zero] at ht
  unfold interiorDiff at ht
  have h₄ : IntegrableOn (fun x => restSpeed d f w (press f w) x - firstRow d f w x)
      (Ico 0 (f.z sLow)) := h₁.sub h₂
  rw [integral_add h₄ h₃,integral_sub h₁ h₂,integral_div,← inside_square hf w] at ht
  have he : (trial d f w).first = ∫ x in Ico 0 (f.z sLow), firstRow d f w x := rfl
  rw [he,link_start hn hf hw]
  linarith only [ht]

end TrialFlow

end PeriodicFronts
