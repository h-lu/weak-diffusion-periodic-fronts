module
public import Solutions.CenterParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Oriented interchange of the interior integral with a change of pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def slice (d : ℝ) (f : Shape) (w : ℝ → ℝ) (a b x : ℝ) :=
  ∫ p in a..b, (TrialFlow.trial d f w).response p x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem crossing_response (hp : 0 < p) :
    (∫ x in Ico 0 (f.z sLow), (TrialFlow.trial d f w).response p x) =
      (TrialFlow.trial d f w).primitive p (f.z sLow) := by
  have hz := hf.level low_band
  rw [← innerResponse_end hn hf hw hp,innerResponse,intervalIntegral.integral_of_le hz.1,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx => response_eq hf hw (short hz hx) hp

theorem swap_ordered (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Ico 0 (f.z sLow), slice d f w a b x) =
      ∫ p in a..b, (TrialFlow.trial d f w).primitive p (f.z sLow) := by
  let R := (TrialFlow.trial d f w).response
  have hz := hf.level low_band
  have hc : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ Icc 0 (f.z sLow)) :=
    response_actual hf hw continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ h => ha.trans_le h.1.1) (fun _ h => short_closed hz h.2)
  have hi : Integrable (Function.uncurry R)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ico 0 (f.z sLow)))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self)
  simp only [slice,intervalIntegral.integral_of_le hab]
  refine (integral_integral_swap hi).symm.trans ?_
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hp => crossing_response hn hf hw
    (ha.trans hp.1)

theorem slice_swap (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ico 0 (f.z sLow), slice d f w a b x) =
      ∫ p in a..b, (TrialFlow.trial d f w).primitive p (f.z sLow) := by
  rcases le_total a b with he|he
  · exact swap_ordered hn hf hw ha he
  have hh (x : ℝ) : slice d f w a b x = -slice d f w b a x := by
    rw [slice,slice,intervalIntegral.integral_symm]
  simp_rw [hh]
  rw [integral_neg,swap_ordered hn hf hw hb he,intervalIntegral.integral_symm,neg_neg]

end CenterLaw

end PeriodicFronts
