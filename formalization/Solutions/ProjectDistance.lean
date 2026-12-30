module
public import Solutions.ProjectPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absolute deviation on the half-open exterior using the weighted derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def endGrad (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  (1-x)*|deriv (press f w) x|

theorem left_int {F : ℝ → ℝ} (hz : z < 1) (hi : IntegrableOn F (Ico z 1)) :
    Tendsto (fun t => ∫ x in Ioc z t, F x) (𝓝[<] 1) (𝓝 (∫ x in Ico z 1, F x)) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ico] at hi
  rw [integral_Ico_eq_integral_Ioc]
  exact ((intervalIntegral.continuousOn_primitive hi) 1 (right_mem_Icc.mpr hz.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hz))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hr

theorem endGrad_int : IntegrableOn (endGrad f w) (Ico (f.z sLow) 1) := by
  obtain ⟨C,_,he⟩ := hr.grad_bound hn hf
  refine bounded_int (C := C)
    ((continuousOn_const.sub continuousOn_id).mul (hr.grad_out hn hf).abs) ?_
  intro x hx
  rw [endGrad,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (abs_nonneg _))]
  exact he _ hx

include hw

theorem deviation_L1 :
    (∫ x in Ico (f.z sLow) 1, pressDist f w x) ≤
      ∫ x in Ico (f.z sLow) 1, endGrad f w x := by
  have hz := (hf.level low_band).2
  apply le_of_tendsto_of_tendsto (left_int hz (dist_int hf hw))
    (left_int hz (endGrad_int hn hf hr))
  filter_upwards [Ico_mem_nhdsLT hz] with x hx
  exact prefix_deviation hx (fun _ hy => hr.pressure_at (outer_pos hn hf (outside_seg hx hy)))
    ((hr.grad_out hn hf).mono (outside_seg hx))

end CutCost

end PeriodicFronts
