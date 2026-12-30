module
public import Solutions.ShiftResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The inner response with its displacement contribution evaluated exactly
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem slice_secant (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    ∃ q ∈ uIcc a b, 0 < q ∧ CenterLaw.slice d f w a b x =
      (b-a) * (high f w * takeUp f w x a b + residual f w q x) := by
  obtain ⟨q,hq,he⟩ := TraceCost.pressure_mean (residual_cont hf hw hx) ha hb
  refine ⟨q,hq,pos_interval ha hb hq,?_⟩
  have hres : (∫ p in a..b, residual f w p x) =
      ∫ p in a..b, (TrialFlow.trial d f w).response p x -
        high f w / Sweep.reach f * dilation f w p x :=
    intervalIntegral.integral_congr (fun _ hp => residual_eq hf hw hx (pos_interval ha hb hp))
  rw [intervalIntegral.integral_sub (TrialFlow.response_int hf hw hx ha hb)
      ((dilation_int hf hw hx ha hb).const_mul _),intervalIntegral.integral_const_mul,
    dilation_average hf hw hx ha hb,mul_left_comm _ ((b-a)*takeUp _ _ _ _ _),
    div_mul_cancel₀ _ (reach_pos hf).ne'] at hres
  rw [CenterLaw.slice,mul_add,← he,hres]
  ring

theorem inner_secant (hx : x ∈ levels) (p : ℝ) :
    ∃ q ∈ uIcc (CenterLaw.base f w) (press f w x), 0 < q ∧
      CenterLaw.inner d f w p x = dev f w x *
        (high f w * takeUp f w x (CenterLaw.base f w) (press f w x) +
          residual f w q x - CenterLaw.weight d f w x * CenterLaw.full d f w p) := by
  obtain ⟨q,hq,h₀,he⟩ := slice_secant hf hw hx (CenterLaw.base_pos hf hw) (press_pos hf hw hx)
  refine ⟨q,hq,h₀,?_⟩
  rw [CenterLaw.inner,CenterLaw.direct,he,dev,CenterLaw.base]
  ring

end ShiftMode

end PeriodicFronts
