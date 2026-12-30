module
public import Solutions.TrialInnerIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Outer dissipation, the boundary term and the fourth signed contribution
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem outer_row (hy : y ∈ Ico (f.z sLow) 1) :
    restSpeed d f w (press f w) y =
      diffPrim d f w y * deriv (press f w) y -
      ((trial d f w).outside y + edgeTerm (trial d f w) y)/2 := by
  have hp := press_pos hf hw (outer_mem hf hy)
  rw [restSpeed,restRate,optRate_one hf hw hp,optRate_outer hn hf hw hp hy,diffPrim]
  have ho : (trial d f w).outside y = (trial d f w).factor y (press f w y) *
      B y * deriv (press f w) y ^ 2 := rfl
  have he : edgeTerm (trial d f w) y = (trial d f w).factor y (press f w y) *
      (1-y) * dev f w y * deriv (press f w) y := rfl
  rw [ho,he]
  ring

variable (hr : Regular f w)
include hr

theorem outer_identity :
    (∫ y in Ico (f.z sLow) 1, restSpeed d f w (press f w) y) =
      (trial d f w).fourth - ((trial d f w).No ^ 2 + (trial d f w).boundary) / 2 := by
  have h₁ := fourth_int hn hf hw hr
  have h₂ := outside_int hn hf hw hr
  have h₃ := edge_int hn hf hw hr
  have h₄ : IntegrableOn (fun y => (trial d f w).outside y + edgeTerm (trial d f w) y)
      (Ico (f.z sLow) 1) := h₂.add h₃
  have he : EqOn (restSpeed d f w (press f w))
      (fun y => diffPrim d f w y * deriv (press f w) y -
        ((trial d f w).outside y + edgeTerm (trial d f w) y)/2) (Ico (f.z sLow) 1) :=
    fun _ hy => outer_row hn hf hw hy
  rw [setIntegral_congr_fun measurableSet_Ico he,integral_sub h₁ (h₄.div_const _),
    integral_div,integral_add h₂ h₃,← outside_square hn hf hw]
  rfl

theorem payoff_identity (hi : IntegrableOn (restSpeed d f w (press f w)) levels) :
    let b := trial d f w
    payoffRate d f w b.c b.h = (-b.Ni ^ 2 - b.No ^ 2 - b.boundary +
      2 * (b.first + b.second + b.third + b.fourth)) / 2 := by
  dsimp only
  change payoffRate d f w (center d f w) (press f w) = _
  rw [payoffRate,split_levels (hf.level low_band) hi,← add_assoc,
    inner_identity hn hf hw hr hi,outer_identity hn hf hw hr]
  ring

end TrialFlow

end PeriodicFronts
