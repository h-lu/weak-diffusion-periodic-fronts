module
public import Solutions.CenterInterface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Combined coefficients of the signed response before either absolute value is taken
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

def inner (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  direct d f w x - weight d f w x * dev f w x * full d f w p

def outer (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  diffPrim d f w x - survival d f w x * full d f w p

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem inner_int (p : ℝ) : IntegrableOn (inner d f w p) (Ico 0 (f.z sLow)) :=
  (direct_int hf hw).sub
    (((weighted_int hn hf hw (base f w)).mono_set (short (hf.level low_band))).mul_const _)

theorem inner_integral (p : ℝ) :
    (∫ x in Ico 0 (f.z sLow), inner d f w p x) =
      (∫ x in Ico 0 (f.z sLow), direct d f w x) -
      (∫ x in Ico 0 (f.z sLow), weight d f w x * dev f w x) * full d f w p := by
  have hv : IntegrableOn (fun x => weight d f w x * dev f w x) (Ico 0 (f.z sLow)) :=
    (weighted_int hn hf hw (base f w)).mono_set (short (hf.level low_band))
  unfold inner
  rw [integral_sub (direct_int hf hw) (hv.mul_const _),integral_mul_const]

variable (hr : Regular f w)
include hr

theorem exterior_flux_int :
    IntegrableOn (fun x => survival d f w x * deriv (press f w) x) (Ico (f.z sLow) 1) := by
  apply ((flux_int hn hf hw hr).mono_set (Ico_subset_Ico_left (hf.level low_band).1)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [flux,mirror_grad _ _ (outer_pos hn hf hx)]

omit hn hf hw hr in
theorem outer_expand (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :
    outer d f w p x * deriv (press f w) x =
      diffPrim d f w x * deriv (press f w) x -
        survival d f w x * deriv (press f w) x * full d f w p := by
  unfold outer
  ring

theorem outer_int (p : ℝ) :
    IntegrableOn (fun x => outer d f w p x * deriv (press f w) x) (Ico (f.z sLow) 1) := by
  simp_rw [outer_expand]
  exact (fourth_int hn hf hw hr).sub ((exterior_flux_int hn hf hw hr).mul_const _)

theorem outer_integral (p : ℝ) :
    (∫ x in Ico (f.z sLow) 1, outer d f w p x * deriv (press f w) x) =
      (TrialFlow.trial d f w).fourth -
      (∫ x in Ico (f.z sLow) 1, survival d f w x * deriv (press f w) x) * full d f w p := by
  simp_rw [outer_expand]
  rw [integral_sub (fourth_int hn hf hw hr) ((exterior_flux_int hn hf hw hr).mul_const _),
    integral_mul_const]
  rfl

theorem combined :
    ∃ p ∈ uIcc (center d f w) (base f w), 0 < p ∧
      (TrialFlow.trial d f w).first + (TrialFlow.trial d f w).second +
      (TrialFlow.trial d f w).third + (TrialFlow.trial d f w).fourth =
        (∫ x in Ico 0 (f.z sLow), inner d f w p x) +
        ∫ x in Ico (f.z sLow) 1, outer d f w p x * deriv (press f w) x := by
  obtain ⟨p,hp,h₀,he⟩ := join_mean hn hf hw
  refine ⟨p,hp,h₀,?_⟩
  rw [interior_sum hn hf hw,he,inner_integral hn hf hw,outer_integral hn hf hw hr,
    base,← neg_sub (center d f w),center_exterior hn hf hw hr]
  ring

end CenterLaw

end PeriodicFronts
