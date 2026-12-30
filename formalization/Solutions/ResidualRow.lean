module
public import Solutions.LateRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Isolating a spatial error after a common weighted trace estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

def weighted (d : ℝ) (f : Shape) (w : ℝ → ℝ) (D : MeanTrace.Weight) (x : ℝ) :=
  |press f w x - TrialFlow.project d f w| * D.eval x * (TrialFlow.trial d f w).Ni

def excess (d : ℝ) (f : Shape) (w : ℝ → ℝ) (D : MeanTrace.Weight) :=
  firstRow d f w - weighted d f w D

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem weighted_int (D : MeanTrace.Weight) :
    IntegrableOn (weighted d f w D) (Ico 0 (f.z sLow)) := by
  have hz := hf.level low_band
  have he := ((press_cont hf hw).mono (TrialFlow.short_closed hz)).sub
    (continuousOn_const (c := TrialFlow.project d f w))
  exact (((he.abs.mul D.cont.continuousOn).mul
    continuousOn_const).integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem excess_int (D : MeanTrace.Weight) :
    IntegrableOn (excess d f w D) (Ico 0 (f.z sLow)) :=
  Integrable.sub (first_int hf hw) (weighted_int hf hw D)

theorem main_part (hr : Regular f w) (hC : 0 ≤ C) (hd : D.Fits (f.z sLow) C)
    (he : MeanTrace.Edge d f w D D 0) :
    (∫ y in Ico 0 (f.z sLow), weighted d f w D y) + (TrialFlow.trial d f w).second ≤
      C * (TrialFlow.trial d f w).Ni^2 := by
  refine MeanTrace.actual hf hw hr hC hd hd (weighted_int hf hw D) ?_ ?_
  · intro y _
    rw [signed_abs]
    exact le_rfl
  unfold MeanTrace.Edge at he
  rwa [zero_mul,add_zero] at he

theorem recover (hr : Regular f w) (hC : 0 ≤ C) (hd : D.Fits (f.z sLow) C)
    (he : MeanTrace.Edge d f w D D 0)
    (hx : (∫ y in Ico 0 (f.z sLow), excess d f w D y) ≤ t*(TrialFlow.trial d f w).Ni^2) :
    let b := TrialFlow.trial d f w
    b.first + b.second ≤ (C+t)*b.Ni^2 := by
  have hi : IntegrableOn (firstRow d f w) (Ico 0 (f.z sLow)) := first_int hf hw
  simp only [excess,Pi.sub_apply] at hx
  rw [integral_sub hi (weighted_int hf hw D)] at hx
  change (∫ y in Ico 0 (f.z sLow), firstRow d f w y) + _ ≤ _
  linarith only [main_part hf hw hr hC hd he,hx]

end Residual

end PeriodicFronts
