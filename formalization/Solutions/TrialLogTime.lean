module
public import Solutions.TrialLogTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the fixed-weight trial equation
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

theorem logResidual_time (h : SampleLimit A W k M G) (hl : floorS d < sLow)
    (hw : Speed w) (q : ℝ) (hv : 0 < v) (t : ℝ) :
    HasDerivAt (fun u => logResidual (path G u) w q v)
      (form w (fun s => (recip (path G t) 1 v s - q) * signal (path G t) w s)) t := by
  have g := path_curve h hw
  let D := fun u s => (recip (path G u) 1 v s - q) * signal (path G u) w s
  have hc : ContinuousOn (Function.uncurry D) (plane band) :=
    ((g.reciprocal (L := id) (Y := fun _ => 1) (R := fun _ => v)
      continuousOn_id continuousOn_const continuousOn_const (fun _ _ => zero_le_one)
      (fun _ _ => hv)).sub continuousOn_const).mul (path_signal h hw)
  refine (form_time hw (H := fun u => logTest (path G u) q v) (D := D)
    (fun _ => logTest_cont (g.valid _) q hv) hc ?_ t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => logResidual_eq (g.valid _) hw q hv)
  intro u s hs
  have hd := disp_time h hw hl hs u
  refine ((hd.const_mul q).fun_sub
    ((hd.const_add v).log (trial_den (g.valid _) hv hs).ne')).congr_deriv ?_
  simp only [D,recip,one_mul]
  ring

def trialSlope (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  -(sqMean f w 1 v * (f.travel w / width))

theorem logResidual_deriv (hf : f.Valid d) (hw : Speed w) (q : ℝ) (hv : 0 < v) :
    HasDerivAt (logResidual f w q) (trialSlope f w v) v :=
  (((mean_deriv hf hw zero_le_one hv).sub_const q).mul_const _).congr_deriv
    (by rw [trialSlope,neg_mul])

theorem Curve.trialSlope_cont (h : Curve d w G) :
    ContinuousOn (fun u : ℝ × ℝ => trialSlope (G u.1) w u.2) (plane (Ioi 0)) :=
  ((h.averaged (S := plane (Ioi 0)) (L := Prod.fst) (F := fun u s => recip (G u.1) 1 u.2 s ^ 2)
    continuous_fst.continuousOn (by simpa only [Pi.pow_apply,Function.uncurry] using! (h.reciprocal (S := plane (Ioi 0)) (L := Prod.fst) (Y := fun _ => 1)
      (R := Prod.snd) continuous_fst.continuousOn continuousOn_const continuous_snd.continuousOn
      (fun _ _ => zero_le_one) (fun _ he => he.2)).pow 2)).mul
    ((h.travel.comp continuous_fst).continuousOn.div_const _)).neg

end TrialFlow

end PeriodicFronts
