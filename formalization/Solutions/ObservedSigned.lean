module
public import Solutions.ObservedSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A signed mean estimate for the interior pressure integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open TrialFlow TraceCost AnchorError CenterLaw
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem signs (ha : r ≤ u) (hb : -r ≤ v) (a : ℝ) :
    2*(a*r) ≤ (u-v)*a + (u+v)*|a| := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left ha h]
  rw [abs_of_nonpos h]
  linarith only [mul_le_mul_of_nonpos_left hb h]

def drift (f : Shape) (w : ℝ → ℝ) (a x : ℝ) := press f w x - a

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hr

theorem drift_int (a : ℝ) : IntegrableOn (drift f w a) (Ico 0 (f.z sLow)) := by
  have hi : IntegrableOn (fun _ => CenterLaw.base f w - a) (Ico 0 (f.z sLow)) :=
    integrableOn_const measure_Ico_lt_top.ne
  exact ((dev_int hf hr).add hi).congr_fun (fun x _ => show
    (press f w x - CenterLaw.base f w)+(CenterLaw.base f w-a) = press f w x-a by ring)
      measurableSet_Ico

theorem drift_sum (a : ℝ) :
    (∫ x in Ico 0 (f.z sLow), drift f w a x) =
      total f w + f.z sLow*(CenterLaw.base f w-a) := by
  have hi : IntegrableOn (fun _ => CenterLaw.base f w - a) (Ico 0 (f.z sLow)) :=
    integrableOn_const measure_Ico_lt_top.ne
  have he (x : ℝ) : drift f w a x = dev f w x+(CenterLaw.base f w-a) := by
    rw [drift,dev,CenterLaw.base]
    ring
  simp_rw [he]
  rw [integral_add (dev_int hf hr) hi,setIntegral_const,Real.volume_real_Ico_of_le
    (hf.level low_band).1,sub_zero,smul_eq_mul,total]

include hn hw

theorem row_signed (ha : 0 < a) (hx : x ∈ levels) :
    2 * row d f w a x ≤ (forward f w - backward f w)*drift f w a x +
      (forward f w + backward f w)*|drift f w a x| := by
  obtain ⟨p,_,hp,he⟩ := row_point hf hw ha hx
  have h := (response_fits hn hf hw hr hp hx).signed
  rw [he]
  exact signs h.2 (neg_le.mp h.1) _

theorem bulk_signed (ha : 0 < a) :
    2 * bulk d f w a ≤ (forward f w - backward f w)*
      (total f w + f.z sLow*(CenterLaw.base f w-a)) +
      (forward f w + backward f w)*(∫ x in Ico 0 (f.z sLow), |drift f w a x|) := by
  have hi := (drift_int hf hr a).const_mul (forward f w - backward f w)
  have hj := (drift_int hf hr a).abs.const_mul (forward f w + backward f w)
  have he := setIntegral_mono_on ((row_int hf hw ha).const_mul 2) (hi.add hj)
    measurableSet_Ico (fun _ hx => row_signed hn hf hw hr ha (short (hf.level low_band) hx))
  simp only [Pi.add_apply] at he
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,integral_const_mul,
    drift_sum hf hr] at he
  exact he

end ObservedMean

end PeriodicFronts
