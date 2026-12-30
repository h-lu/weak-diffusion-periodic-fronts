module
public import Solutions.TrialRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An implicit equation with fixed signed weights for the trial velocity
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

def logTest (f : Shape) (q v s : ℝ) := q * disp f s - log (v + disp f s)
def logResidual (f : Shape) (w : ℝ → ℝ) (q v : ℝ) :=
  (mean f w 1 v - q) * (f.travel w / width)

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem trial_den (hv : 0 < v) (hs : s ∈ band) : 0 < v + disp f s :=
  add_pos_of_pos_of_nonneg hv (disp_nonneg hf hs)

theorem logTest_cont (q : ℝ) (hv : 0 < v) : ContinuousOn (logTest f q v) band :=
  (continuousOn_const.mul (disp_cont hf)).sub
    ((continuousOn_const.add (disp_cont hf)).log fun _ hs => (trial_den hf hv hs).ne')

include hw

theorem logResidual_eq (q : ℝ) (hv : 0 < v) :
    logResidual f w q v = form w (logTest f q v) := by
  let D := fun s => f.j s / width * (q - recip f 1 v s)
  have he := by_parts hw (logTest_cont hf q hv) (V := D)
    ((hf.j_cont.div_const _).mul (continuousOn_const.sub (recip_cont hf zero_le_one hv)))
    (fun s hs => by
      have hd := disp_deriv hf hs
      refine ((hd.const_mul q).fun_sub ((hd.const_add v).log
        (trial_den hf hv (Ioo_subset_Icc_self hs)).ne')).congr_deriv ?_
      simp only [D,recip,one_mul]
      ring)
  have ha := avg_affine hf hw (recip_cont hf zero_le_one hv) (-1) q
  rw [avg,div_eq_iff (hf.travel_pos hw).ne',total] at ha
  have hh (s : ℝ) : w s * D s = (w s * f.j s * (-1 * recip f 1 v s + q)) / width := by
    unfold D
    ring
  simp_rw [hh] at he
  rw [integral_div,ha] at he
  rw [logResidual,mean,← neg_neg (form _ _),← he]
  ring

theorem mean_velocity (hx : x ∈ openLevels) (hp : 0 < p) :
    mean f w 1 (velocity f w x p) = p * B x := by
  have he := avg_affine hf hw (solvedQ_cont hf hw (B_mem hx) hp) (B x) 0
  rw [add_zero,show avg f w (solvedQ f w (B x) p) = p from (solve hf hw (B_mem hx) hp).2] at he
  rw [mean,mul_comm p,← he]
  apply avg_congr
  intro s _
  simpa only [add_zero,solvedQ,Q,recip,one_mul] using Q_scaled f w p s hx

theorem velocity_norm (x p : ℝ) :
    sqMean f w 1 (velocity f w x p) * (f.travel w / width) = normSq f w p x := by
  rw [sqMean,avg,← mul_div_assoc,div_mul_cancel₀ _ (hf.travel_pos hw).ne',normSq,total,
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  simp only [recip,one_mul,clock,Q]
  ring

end TrialFlow

end PeriodicFronts
