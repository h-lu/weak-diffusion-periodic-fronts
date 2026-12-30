module
public import Solutions.ResponseSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interchanging the full spatial primitive and the pressure integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def blend (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  TrialFlow.weighted f w p (widthEnd d f w p) x

def slice (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q x : ℝ) :=
  ∫ t in p..q, blend d f w t x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem blend_cont (hp : 0 < p) (q : ℝ) :
    ContinuousOn (Function.uncurry (blend d f w)) (Icc p q ×ˢ Icc (0:ℝ) 1) := by
  have hi (t : ℝ × ℝ) (ht : t ∈ Icc p q ×ˢ Icc (0:ℝ) 1) : 0 < t.1 :=
    hp.trans_le ht.1.1
  have hc := TrialFlow.response_cont hf hw continuous_fst.continuousOn continuous_snd.continuousOn
    hi (fun _ ht => closed_mem ht.2)
  have he := W_cont hn hf hw continuousOn_const continuous_fst.continuousOn
    (fun _ _ => right_mem_Icc.mpr (hf.level low_band).2.le) hi
  exact (continuousOn_const.inf ((continuousOn_const.sub continuous_snd.continuousOn).div
    he (fun _ ht => (end_mem hn hf hw (hi _ ht)).1.ne'))).mul hc

theorem blend_int (hp : 0 < p) (q : ℝ) :
    Integrable (Function.uncurry (blend d f w))
      ((volume.restrict (Ioc p q)).prod (volume.restrict (Ico (0:ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact ((blend_cont hn hf hw hp q).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self)

theorem slice_int (hp : 0 < p) (he : p ≤ q) :
    IntegrableOn (slice d f w p q) (Ico (0:ℝ) 1) := by
  change IntegrableOn (fun x => slice d f w p q x) _
  simp only [slice,intervalIntegral.integral_of_le he]
  exact (blend_int hn hf hw hp q).integral_prod_right

theorem swap (hp : 0 < p) (he : p ≤ q) :
    (∫ t in p..q, (TrialFlow.trial d f w).primitive t 1) =
      ∫ x in Ico (0:ℝ) 1, slice d f w p q x := by
  simp only [slice,intervalIntegral.integral_of_le he]
  refine Eq.trans ?_ (integral_integral_swap (blend_int hn hf hw hp q))
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  rw [primitive_eq hf hw (hp.trans ht.1) (right_mem_Icc.mpr (hf.level low_band).2.le),
    accumulated,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  rfl

end ResponseChord

end PeriodicFronts
